//! Follows the imports of TypeScript and JavaScript files to other files of the same project.
//!
//! A calculation often uses a constant, a helper or a type from another file.
//! [`Project::inline`] puts what the functions of a file need from there in the place of the
//! import, so that everything else only ever has to deal with one file. Values from packages
//! stay where they are.

use std::collections::{HashMap, HashSet};
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

use serde_json::Value;

use super::list::SKIPPED_DIRECTORIES;
use super::typescript::{Declared, Exported, Import, Module, without_comments};

/// How many files an import can lead through, one after the other.
const MAX_STEPS: usize = 12;
const ENDINGS: [&str; 6] = ["ts", "tsx", "mts", "js", "jsx", "mjs"];

/// The files of a project, as far as they were read.
#[derive(Debug, Default)]
pub struct Project {
    files: HashMap<PathBuf, Option<Rc<str>>>,
    /// Where names such as `@/lib/dates` lead, by the directory of the file.
    aliases: HashMap<PathBuf, Rc<Vec<Alias>>>,
    /// The directories of the packages that are part of the project, by its root.
    packages: HashMap<PathBuf, Rc<HashMap<String, PathBuf>>>,
    /// The root of the project, by the directory of the file.
    roots: HashMap<PathBuf, Option<PathBuf>>,
    /// The source of a file with everything that something in it needs. `None` while it is
    /// being put together: files can import each other.
    complete: HashMap<(PathBuf, String), Option<Rc<str>>>,
    /// Where the names in imports lead, by the directory of the file.
    resolved: HashMap<(PathBuf, String), Option<PathBuf>>,
}

/// `@/*` and what the star stands for.
#[derive(Debug)]
struct Alias {
    before: String,
    after: String,
    has_star: bool,
    targets: Vec<String>,
}

impl Project {
    /// The source of the file at `path`, with everything its functions need from other files
    /// of the project in place of the imports.
    pub fn inline(&mut self, path: &Path, source: &str) -> String {
        let module = Module::read(source);
        let functions: Vec<&str> = module.functions().iter().map(|one| one.name).collect();
        self.inline_for(&absolute(path), source, &functions, 0)
    }

    fn inline_for(&mut self, path: &Path, source: &str, names: &[&str], steps: usize) -> String {
        let module = Module::read(source);
        let imports = module.imports(names);
        let mut taken: HashSet<String> = module.names().map(String::from).collect();
        // Every import once, with what replaces each of its names.
        let mut statements: Vec<(&Import<'_>, Vec<String>)> = Vec::new();
        for import in &imports {
            if !statements
                .iter()
                .any(|(known, _)| known.statement == import.statement)
            {
                statements.push((import, Vec::new()));
            }
            let found = self.replacement(path, &module, import, &mut taken, steps);
            let (_, texts) = statements.last_mut().expect("it was just added");
            texts.push(found.unwrap_or_else(|| {
                let Import {
                    local, name, from, ..
                } = import;
                match *name {
                    "default" => format!("import {local} from '{from}';"),
                    "*" => format!("import * as {local} from '{from}';"),
                    name => format!("import {{ {name} as {local} }} from '{from}';"),
                }
            }));
        }
        let mut text = String::new();
        let mut at = 0;
        statements.sort_by_key(|(import, _)| import.statement.start);
        for (import, texts) in statements {
            text.push_str(&source[at..import.statement.start]);
            text.push_str(&texts.join("\n"));
            text.push('\n');
            at = import.statement.end;
        }
        text + &source[at..]
    }

    /// The source of a file of the project with everything that `name` in it needs. `None` if
    /// this leads back to the same.
    fn complete(&mut self, file: &Path, name: &str, steps: usize) -> Option<Rc<str>> {
        let key = (file.to_path_buf(), name.to_string());
        if let Some(known) = self.complete.get(&key) {
            return known.clone();
        }
        let source = self.read(file)?;
        self.complete.insert(key.clone(), None);
        let complete: Rc<str> = self.inline_for(file, &source, &[name], steps + 1).into();
        self.complete.insert(key, Some(complete.clone()));
        Some(complete)
    }

    /// What can stand in the place of an imported name. `None` if it comes from a package, or
    /// needs something from one itself.
    fn replacement(
        &mut self,
        path: &Path,
        module: &Module<'_>,
        import: &Import<'_>,
        taken: &mut HashSet<String>,
        steps: usize,
    ) -> Option<String> {
        if steps == MAX_STEPS {
            return None;
        }
        let file = self.resolve(path, import.from)?;
        let local = import.local;
        if import.name == "*" {
            let members = module.members_of(local);
            let members = members.into_iter().map(|member| {
                let (file, own) = self.find(&file, member, steps)?;
                Some(format!("{member}: {}", self.value(&file, &own, steps)?))
            });
            let members: Vec<String> = members.collect::<Option<_>>()?;
            return Some(format!("const {local} = {{ {} }};", members.join(", ")));
        }
        let (file, own) = self.find(&file, import.name, steps)?;
        let complete = self.complete(&file, &own, steps)?;
        let module = Module::read(&complete);
        let declared = module.declared(&own)?;
        let mut texts = Vec::new();
        if declared != Declared::Value {
            for (name, text) in module.types_for(&own) {
                if name == own {
                    if own != local {
                        texts.push(format!("type {local} = {own};"));
                    }
                    if own == local || taken.insert(own.clone()) {
                        texts.push(text);
                    }
                } else if taken.insert(name.to_string()) {
                    texts.push(text);
                }
            }
        }
        if declared != Declared::Type {
            texts.push(format!(
                "const {local} = {};",
                self.value(&file, &own, steps)?
            ));
        }
        Some(texts.join("\n"))
    }

    /// An expression for something that a file declares at its top level.
    fn value(&mut self, file: &Path, name: &str, steps: usize) -> Option<String> {
        let complete = self.complete(file, name, steps)?;
        let module = Module::read(&complete);
        if !module.is_complete(name) {
            return None;
        }
        let code = module.slice(&[name], false).ok()?;
        Some(format!("(() => {{\n{code}\nreturn {name};\n}})()"))
    }

    /// The file that declares what another one exports, and its name there.
    fn find(&mut self, file: &Path, name: &str, steps: usize) -> Option<(PathBuf, String)> {
        if steps == MAX_STEPS {
            return None;
        }
        let source = self.read(file)?;
        let module = Module::read(&source);
        match module.exported(name) {
            Exported::Here(own) => match module.imported(own) {
                Some(import) if import.name != "*" => {
                    let next = self.resolve(file, import.from)?;
                    self.find(&next, import.name, steps + 1)
                }
                Some(_) => None,
                None => Some((file.to_path_buf(), own.to_string())),
            },
            Exported::There(other, from) => {
                let next = self.resolve(file, from)?;
                self.find(&next, other, steps + 1)
            }
            Exported::Perhaps(files) => files.into_iter().find_map(|from| {
                let next = self.resolve(file, from)?;
                self.find(&next, name, steps + 1)
            }),
        }
    }

    fn read(&mut self, path: &Path) -> Option<Rc<str>> {
        let known = self.files.entry(path.to_path_buf());
        let read = || Some(std::fs::read_to_string(path).ok()?.into());
        known.or_insert_with(read).clone()
    }

    /// The file of the project that an import in the file `from` means.
    fn resolve(&mut self, from: &Path, name: &str) -> Option<PathBuf> {
        let directory = from.parent()?;
        let key = (directory.to_path_buf(), name.to_string());
        if let Some(known) = self.resolved.get(&key) {
            return known.clone();
        }
        let file = self.look_up(directory, name);
        self.resolved.insert(key, file.clone());
        file
    }

    fn look_up(&mut self, directory: &Path, name: &str) -> Option<PathBuf> {
        if name.starts_with('.') {
            return file_at(&directory.join(name));
        }
        let aliases = self.aliases(directory);
        let mut targets = aliases.iter().filter_map(|alias| {
            let star = name.strip_prefix(&alias.before)?;
            let star = star.strip_suffix(&alias.after)?;
            (alias.has_star || star.is_empty()).then_some((alias, star))
        });
        let file = targets.find_map(|(alias, star)| {
            let mut targets = alias.targets.iter();
            targets.find_map(|target| file_at(Path::new(&target.replacen('*', star, 1))))
        });
        file.or_else(|| self.package_file(directory, name))
    }

    /// `paths` in the settings of the TypeScript compiler, the most specific ones first.
    fn aliases(&mut self, directory: &Path) -> Rc<Vec<Alias>> {
        if let Some(known) = self.aliases.get(directory) {
            return known.clone();
        }
        let mut names = directory.ancestors().flat_map(|directory| {
            ["tsconfig.json", "jsconfig.json"].map(|name| directory.join(name))
        });
        let settings = names.find(|path| path.is_file());
        let mut aliases = settings.map_or(Vec::new(), |path| self.paths(&path, 0));
        aliases.sort_by_key(|alias| std::cmp::Reverse(alias.before.len()));
        let aliases = Rc::new(aliases);
        self.aliases
            .insert(directory.to_path_buf(), aliases.clone());
        aliases
    }

    fn paths(&mut self, settings: &Path, steps: usize) -> Vec<Alias> {
        let Some(json) = self.json(settings) else {
            return Vec::new();
        };
        let directory = settings.parent().unwrap_or(Path::new(""));
        let options = &json["compilerOptions"];
        if let Some(paths) = options["paths"].as_object() {
            let base = directory.join(options["baseUrl"].as_str().unwrap_or("."));
            let aliases = paths.iter().map(|(name, targets)| {
                let (before, after) = name.split_once('*').unwrap_or((name, ""));
                let targets = targets.as_array().into_iter().flatten();
                let targets = targets.filter_map(Value::as_str);
                Alias {
                    before: before.to_string(),
                    after: after.to_string(),
                    has_star: name.contains('*'),
                    targets: targets.map(|target| text(&base.join(target))).collect(),
                }
            });
            return aliases.collect();
        }
        let extended = match &json["extends"] {
            Value::Array(files) => files.iter().filter_map(Value::as_str).collect(),
            file => Vec::from_iter(file.as_str()),
        };
        let mut found = extended
            .into_iter()
            .filter(|name| name.starts_with('.'))
            .map(|name| {
                let path = directory.join(name);
                match path.is_file() {
                    true => path,
                    false => PathBuf::from(text(&path) + ".json"),
                }
            });
        match found.next().filter(|_| steps < MAX_STEPS) {
            Some(next) => self.paths(&next, steps + 1),
            None => Vec::new(),
        }
    }

    /// The file that stands for another package of the same project, as in `@shop/shared` or
    /// `@shop/shared/dates`.
    fn package_file(&mut self, directory: &Path, name: &str) -> Option<PathBuf> {
        let root = self.root(directory)?;
        let packages = self.packages(&root);
        let (package, home) = packages.iter().find(|(package, _)| {
            let rest = name.strip_prefix(package.as_str());
            rest.is_some_and(|rest| rest.is_empty() || rest.starts_with('/'))
        })?;
        let inside = name[package.len()..].trim_start_matches('/');
        let json = self.json(&home.join("package.json"))?;
        let mut entries = Vec::new();
        let key = if inside.is_empty() {
            ".".to_string()
        } else {
            format!("./{inside}")
        };
        paths_in(&json["exports"][&key], &mut entries);
        if inside.is_empty() {
            paths_in(&json["exports"], &mut entries);
            for key in ["source", "module", "main", "types"] {
                entries.extend(json[key].as_str().map(String::from));
            }
            entries.extend(["src/index.ts", "index.ts"].map(String::from));
        } else {
            entries.extend([format!("src/{inside}"), inside.to_string()]);
        }
        // What is published is made from the sources, which are usually in `src`.
        let entries = entries.iter().flat_map(|entry| {
            let sources = ["dist/", "build/", "lib/"].map(|made| entry.replacen(made, "src/", 1));
            sources.into_iter().chain([entry.clone()])
        });
        let mut files = entries.filter_map(|entry| file_at(&home.join(entry)));
        files.find(|file| !text(file).ends_with(".d.ts"))
    }

    fn root(&mut self, directory: &Path) -> Option<PathBuf> {
        let find = || {
            let mut directories = directory.ancestors();
            let root = directories.find(|directory| {
                let marks = [".git", "pnpm-workspace.yaml"];
                marks.iter().any(|mark| directory.join(mark).exists())
                    || std::fs::read_to_string(directory.join("package.json"))
                        .is_ok_and(|text| text.contains("\"workspaces\""))
            });
            root.map(Path::to_path_buf)
        };
        let known = self.roots.entry(directory.to_path_buf());
        known.or_insert_with(find).clone()
    }

    fn packages(&mut self, root: &Path) -> Rc<HashMap<String, PathBuf>> {
        if let Some(known) = self.packages.get(root) {
            return known.clone();
        }
        let mut found = HashMap::new();
        let mut directories = vec![(root.to_path_buf(), 0)];
        while let Some((directory, depth)) = directories.pop() {
            if let Some(name) = self.json(&directory.join("package.json")) {
                if let Some(name) = name["name"].as_str() {
                    found.insert(name.to_string(), directory.clone());
                }
            }
            let entries = std::fs::read_dir(&directory)
                .into_iter()
                .flatten()
                .flatten();
            for entry in entries.filter(|_| depth < 3) {
                let name = entry.file_name().to_string_lossy().into_owned();
                let is_directory = entry.file_type().is_ok_and(|kind| kind.is_dir());
                if is_directory
                    && !name.starts_with('.')
                    && !SKIPPED_DIRECTORIES.contains(&name.as_str())
                {
                    directories.push((entry.path(), depth + 1));
                }
            }
        }
        let found = Rc::new(found);
        self.packages.insert(root.to_path_buf(), found.clone());
        found
    }

    /// Reads JSON that can have comments and commas at the end of a list.
    fn json(&mut self, path: &Path) -> Option<Value> {
        let text = without_comments(&self.read(path)?);
        serde_json::from_str(&text).ok()
    }
}

/// All paths in `exports` of a package, whatever they are for.
fn paths_in(exports: &Value, found: &mut Vec<String>) {
    match exports {
        Value::String(path) => found.push(path.clone()),
        Value::Object(kinds) => {
            // `"./dates": ...` is about something else.
            let kinds = kinds.iter().filter(|(kind, _)| !kind.starts_with('.'));
            kinds.for_each(|(_, path)| paths_in(path, found));
        }
        _ => {}
    }
}

/// The file with this path, whose ending can be missing or be the one of what it is compiled
/// to. A directory stands for its `index`.
fn file_at(path: &Path) -> Option<PathBuf> {
    let path = absolute(path);
    let written = text(&path);
    let mut candidates = vec![written.clone()];
    for ending in [".js", ".mjs", ".jsx"] {
        if let Some(stem) = written.strip_suffix(ending) {
            candidates.extend(ENDINGS.map(|ending| format!("{stem}.{ending}")));
        }
    }
    candidates.extend(ENDINGS.map(|ending| format!("{written}.{ending}")));
    candidates.extend(ENDINGS.map(|ending| text(&path.join(format!("index.{ending}")))));
    let mut files = candidates.into_iter().map(PathBuf::from);
    files.find(|file| {
        let ending = file.extension().map(|ending| ending.to_string_lossy());
        ending.is_some_and(|ending| ENDINGS.contains(&&*ending)) && file.is_file()
    })
}

fn text(path: &Path) -> String {
    path.to_string_lossy().into_owned()
}

/// The path from the root, without `.` and `..`, so that every file has only one.
fn absolute(path: &Path) -> PathBuf {
    let path = std::path::absolute(path).unwrap_or(path.to_path_buf());
    let mut plain = PathBuf::new();
    for component in path.components() {
        match component {
            Component::ParentDir => {
                plain.pop();
            }
            Component::CurDir => {}
            other => plain.push(other),
        }
    }
    plain
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean::runner::TempDir;
    use crate::translator::SourceLanguage;
    use crate::translator::list::calculations;

    const FILES: &[(&str, &str)] = &[
        (".git/HEAD", ""),
        (
            "tsconfig.json",
            "{ // for the app\n \"extends\": \"./tsconfig.base\", }",
        ),
        (
            "tsconfig.base.json",
            "{ \"compilerOptions\": { \"paths\": { \"@/*\": [\"./none/*\", \"./src/*\"], }, } }",
        ),
        (
            "src/price.ts",
            "\
import { VAT, type Plan, clamp as limit } from './config';
import * as rates from '@/rates';
import round, { Level } from '@shop/shared';
import type { Order } from '@shop/shared';
import { z } from 'zod';
import { schema } from './schema';
import { Item } from './circle';
// Prices
export function gross(net: number, plan: Plan): number {
  return plan === 'free' ? net : limit(net * VAT, 0, rates.MAX);
}
export const level = (n: number, from: Level) => (n > 10 ? Level.High : from);
export const total = (order: Order) => round(order.net + order.tax) - order.items.length;
export const checked = (n: number) => z.number().parse(n) * 2;
export const valid = (n: number) => schema.parse(n) * 2;
export const circle = (n: number, item: Item) => n * item.size;
",
        ),
        (
            "src/config.ts",
            "const BASE = 119;\nexport const VAT = BASE / 100;\n\
             export { clamp } from './helpers.js';\n\
             export type Plan = 'free' | Paid;\ntype Paid = 'pro';\n",
        ),
        (
            "src/helpers.ts",
            "export function clamp(n: number, low: number, high: number) {\n  \
             return Math.min(Math.max(n, low), high);\n}\n",
        ),
        (
            "src/rates.ts",
            "import { limits } from './limits';\nexport const MAX = limits.max * 2;\n",
        ),
        (
            "src/limits/index.ts",
            "export const limits = { max: 50 };\nexport let changing = 1;\n",
        ),
        (
            "src/schema.ts",
            "import { z } from 'zod';\nexport const schema = z.number();\n",
        ),
        (
            "src/circle.ts",
            "import { twice } from './price';\nimport { Item as Same } from './circle';\n\
             export interface Item { size: number; next: Same }\n",
        ),
        (
            "packages/shared/package.json",
            "{ \"name\": \"@shop/shared\", \"main\": \"dist/index.js\", \
               \"exports\": { \".\": { \"types\": \"./dist/index.d.ts\", \"default\": \"./dist/index.js\" } } }",
        ),
        (
            "packages/shared/src/index.ts",
            "export * from './levels';\nexport * from './money';\n\
             export { cents as default } from './money';\n",
        ),
        (
            "packages/shared/src/money.ts",
            "export interface Order { net: number; tax: number; items: Item[] }\n\
             interface Item { id: string }\nexport const cents = (n: number) => Math.round(n);\n",
        ),
        (
            "packages/shared/src/levels.ts",
            "export enum Level { Low, High = 5 }\n",
        ),
    ];

    #[test]
    fn follows_imports_within_the_project() {
        let directory = TempDir::create().unwrap();
        for (path, text) in FILES {
            let path = directory.path().join(path);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, text).unwrap();
        }
        let path = directory.path().join("src/price.ts");
        let source = std::fs::read_to_string(&path).unwrap();
        let inlined = Project::default().inline(&path, &source);

        let found = calculations(&inlined, SourceLanguage::TypeScript);
        let found: Vec<_> = found
            .iter()
            .map(|one| (one.name.as_str(), one.obstacle.as_deref().unwrap_or("")))
            .collect();
        assert_eq!(
            found,
            [
                ("gross", ""),
                ("level", ""),
                ("total", ""),
                ("checked", "it needs `z` from 'zod'"),
                ("valid", "it needs `schema` from './schema'"),
                ("circle", ""),
            ],
            "{inlined}"
        );
        let gross = Module::read(&inlined).slice(&["gross"], false).unwrap();
        for expected in [
            "const BASE = 119;",
            "Math.max(n, low)",
            "MAX: (() => {",
            "max: 50",
        ] {
            assert!(
                gross.contains(expected),
                "{expected} is missing in\n{gross}"
            );
        }
        assert!(
            !gross.contains("import") && !gross.contains("cents"),
            "{gross}"
        );
        // The rest of the file is what it was.
        let (_, rest) = source.split_once("// Prices").unwrap();
        assert!(inlined.ends_with(rest), "{inlined}");
    }
}
