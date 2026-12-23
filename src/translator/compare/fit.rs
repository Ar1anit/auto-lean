//! How the parameters of a TypeScript function fit those of its Lean model.

use super::calls;
use super::inputs::Value;
use super::signature::{Integer, Parameter, Signature, Type};
use crate::agent::prompts::count;
use crate::lean::{Definition, Structure};
use crate::translator::typescript::{Function, Ty};

/// Why there are no inputs for a function and its model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Unfit {
    /// The model has the wrong parameters.
    Model(String),
    /// The function takes something that cannot be generated.
    Function(String),
}

/// The type of a parameter in Lean.
enum LeanType<'a> {
    Bool,
    Int,
    Rat,
    Text,
    Option(Box<LeanType<'a>>),
    List(Box<LeanType<'a>>),
    Structure(&'a Structure),
    Other,
}

/// What is wrong with the type of a parameter.
enum Misfit {
    /// It has to be this in the model.
    MustBe(&'static str),
    /// A field of a structure is wrong in this way.
    Field(String),
    Unknown,
}

/// What is known about the types that a file does not define.
pub(super) struct Context<'a> {
    pub structures: &'a [Structure],
    /// Parameters and fields that turned out to be dates when the code was run.
    pub dates: &'a [String],
}

/// What it takes to call the function with inputs that its model can take as well.
pub(super) fn signature(
    function: &Function<'_>,
    model: &Definition,
    context: &Context<'_>,
) -> Result<Signature, Unfit> {
    let parameters = function.parameters.as_ref();
    let parameters = parameters.map_err(|reason| Unfit::Function(reason.clone()))?;
    if parameters.len() != model.parameters.len() {
        return Err(Unfit::Model(format!(
            "`{}` must have the {} of the function `{}`, but it has {}",
            model.name,
            count(parameters.len(), "parameter"),
            function.name,
            model.parameters.len()
        )));
    }
    let types = parameters.iter().zip(&model.parameters);
    let types = types.map(|(parameter, binder)| {
        let in_model = lean_type(&binder.ty, context.structures);
        let name = parameter.text.split([':', '?', '=', ' ']).next();
        let name = name.unwrap_or_default();
        // Without a value, the default one is used.
        let can_be_left_out = parameter.optional
            || (parameter.has_default && matches!(in_model, LeanType::Option(_)));
        let ty = match can_be_left_out {
            true => unite(
                &parameter.ty.clone().or(Ty::Undefined),
                &in_model,
                name,
                context,
            ),
            false => unite(&parameter.ty, &in_model, name, context),
        };
        match ty {
            Ok(ty) => Ok(Parameter {
                ty,
                by_reference: false,
            }),
            Err(Misfit::MustBe(what)) => Err(Unfit::Model(format!(
                "the parameter `{}` of `{}` must be {what} in the model, not `{}`",
                parameter.text,
                function.name,
                as_text(&binder.ty)
            ))),
            Err(Misfit::Field(problem)) => Err(Unfit::Model(problem)),
            Err(Misfit::Unknown) => Err(Unfit::Function(format!(
                "no inputs can be generated for its parameter `{}`",
                parameter.text
            ))),
        }
    });
    Ok(Signature {
        parameters: types.collect::<Result<_, _>>()?,
        signed_result: Some(true),
    })
}

fn as_text(ty: &[String]) -> String {
    ty.join(" ").replace("( ", "(").replace(" )", ")")
}

fn lean_type<'a>(words: &[String], structures: &'a [Structure]) -> LeanType<'a> {
    let boxed = |inner| Box::new(lean_type(inner, structures));
    match words {
        [open, inner @ .., close] if open == "(" && close == ")" => lean_type(inner, structures),
        [one] => match one.as_str() {
            "Bool" => LeanType::Bool,
            "Int" => LeanType::Int,
            "Rat" => LeanType::Rat,
            "String" => LeanType::Text,
            name => {
                let mut structures = structures.iter();
                let found = structures.find(|one| one.name == name || one.qualified_name == name);
                found.map_or(LeanType::Other, LeanType::Structure)
            }
        },
        [outer, inner @ ..] if outer == "Option" => LeanType::Option(boxed(inner)),
        [outer, inner @ ..] if outer == "List" || outer == "Array" => LeanType::List(boxed(inner)),
        _ => LeanType::Other,
    }
}

/// The inputs that suit both the type in the code and the one in the model. If the type
/// in the code says nothing, the one in the model has to do. `name` is that of the parameter
/// or the field.
fn unite(
    code: &Ty,
    model: &LeanType<'_>,
    name: &str,
    context: &Context<'_>,
) -> Result<Type, Misfit> {
    let unite_field = |code: &Ty, model: &LeanType<'_>, name| unite(code, model, name, context);
    let unite = |code: &Ty, model: &LeanType<'_>| unite(code, model, name, context);
    let must_be = |what| Err(Misfit::MustBe(what));
    match (code, model) {
        (Ty::Union(members), model) => {
            let null = members.contains(&Ty::Null);
            let undefined = members.contains(&Ty::Undefined);
            let mut values = members
                .iter()
                .filter(|member| !matches!(member, Ty::Null | Ty::Undefined));
            let value = match (values.next(), values.next()) {
                (Some(only), None) => only,
                _ => &Ty::Other,
            };
            match model {
                _ if !null && !undefined => unite(&Ty::Other, model),
                LeanType::Option(inner) => Ok(Type::Optional {
                    ty: Box::new(unite(value, inner)?),
                    null,
                    undefined,
                }),
                _ => must_be("an `Option`, because it can be missing,"),
            }
        }
        (Ty::Choice(values), model) => {
            let is_text = values.iter().any(|value| value.starts_with('"'));
            let numbers = |decimals: bool| {
                let values = values.iter().map(|value| calls::number_in(value, decimals));
                values.collect::<Option<Vec<_>>>().map(Type::Choice)
            };
            match model {
                LeanType::Text if is_text => {
                    let values = values
                        .iter()
                        .filter_map(|value| serde_json::from_str(value).ok());
                    Ok(Type::Choice(values.map(Value::Text).collect()))
                }
                _ if is_text => must_be("`String`"),
                LeanType::Int => match (numbers(false), numbers(true)) {
                    (Some(whole), _) => Ok(whole),
                    (None, Some(_)) => must_be("`Rat`"),
                    (None, None) => Err(Misfit::Unknown),
                },
                LeanType::Rat => numbers(true).ok_or(Misfit::Unknown),
                _ => must_be("`Int`, or `Rat` if it can have decimals,"),
            }
        }
        (Ty::Null | Ty::Undefined, _) | (Ty::Other, LeanType::Other) => Err(Misfit::Unknown),
        (Ty::Other, LeanType::Option(inner)) => Ok(Type::Optional {
            ty: Box::new(unite(&Ty::Other, inner)?),
            null: true,
            undefined: false,
        }),
        (Ty::Other, LeanType::List(inner)) => Ok(Type::List(Box::new(unite(&Ty::Other, inner)?))),
        (Ty::Other, LeanType::Int) if context.dates.iter().any(|date| date == name) => {
            Ok(Type::Date)
        }
        (Ty::Number | Ty::Other, LeanType::Int) => Ok(Type::Int(Integer::Safe)),
        (Ty::Number | Ty::Other, LeanType::Rat) => Ok(Type::Decimal),
        (Ty::Number, _) => must_be("`Int`, or `Rat` if it can have decimals,"),
        (Ty::Boolean | Ty::Other, LeanType::Bool) => Ok(Type::Bool),
        (Ty::Boolean, _) => must_be("`Bool`"),
        (Ty::Text | Ty::Other, LeanType::Text) => Ok(Type::Text),
        (Ty::Text, _) => must_be("`String`"),
        (Ty::Date, LeanType::Int) => Ok(Type::Date),
        (Ty::Date, _) => must_be("`Int`, for the milliseconds since 1970,"),
        (Ty::List(item), LeanType::List(inner)) => Ok(Type::List(Box::new(unite(item, inner)?))),
        (Ty::List(_), _) => must_be("a `List`"),
        (Ty::Object(_) | Ty::Other, LeanType::Structure(structure)) => {
            let fields = structure.fields.iter().map(|field| {
                let name = field.name.trim_matches(['«', '»']);
                let ty = match code {
                    Ty::Object(fields) => fields.iter().find(|(other, _)| other == name),
                    _ => None,
                };
                let ty = ty.map_or(&Ty::Other, |(_, ty)| ty);
                if *ty == Ty::Other && matches!(code, Ty::Object(fields) if !fields.iter().any(|(other, _)| other == name)) {
                    return Err(Misfit::Field(format!(
                        "the structure `{}` has the field `{name}`, which the type in the code does not have",
                        structure.name
                    )));
                }
                match unite_field(ty, &lean_type(&field.ty, context.structures), name) {
                    Ok(ty) => Ok((name.to_string(), ty)),
                    Err(Misfit::MustBe(what)) => Err(Misfit::Field(format!(
                        "the field `{name}` of `{}` must be {what} in the model, not `{}`",
                        structure.name,
                        as_text(&field.ty)
                    ))),
                    Err(misfit) => Err(misfit),
                }
            });
            Ok(Type::Object {
                name: structure.qualified_name.clone(),
                fields: fields.collect::<Result<_, _>>()?,
            })
        }
        (Ty::Object(_), _) => must_be("a `structure` with the same fields, one on each line,"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean::Spec;
    use crate::translator::typescript::Module;

    fn types(function: &str, model: &str) -> Result<Vec<Type>, Unfit> {
        types_with(function, model, &[])
    }

    fn types_with(function: &str, model: &str, dates: &[String]) -> Result<Vec<Type>, Unfit> {
        let source = format!("type Plan = 'free' | 'team'; function f({function}) {{}}");
        let structures = "structure Order where\n  net : Int\n  note : Option String\n";
        let model = Spec::parse(&format!("{structures}def f {model} : Int := 0")).unwrap();
        let functions = Module::read(&source).functions();
        let context = Context {
            structures: &model.structures(),
            dates,
        };
        let found = signature(&functions[0], &model.definitions()[0], &context)?;
        Ok(found.parameters.into_iter().map(|one| one.ty).collect())
    }

    fn optional(ty: Type, null: bool, undefined: bool) -> Type {
        Type::Optional {
            ty: Box::new(ty),
            null,
            undefined,
        }
    }

    #[test]
    fn the_model_decides_what_the_code_leaves_open() {
        let whole = || Type::Int(Integer::Safe);
        let list = |ty| Type::List(Box::new(ty));
        let number = |text, decimals| calls::number_in(text, decimals).unwrap();
        let order = |note| Type::Object {
            name: "Order".to_string(),
            fields: vec![("net".to_string(), whole()), ("note".to_string(), note)],
        };
        for (function, model, expected) in [
            (
                "a: number, b: number",
                "(a : Int) (b : Rat)",
                vec![whole(), Type::Decimal],
            ),
            (
                "a: Date, b: string, c = false",
                "(a : Int) (b : String) (c : Bool)",
                vec![Type::Date, Type::Text, Type::Bool],
            ),
            (
                "a: Plan, b?: -1 | 0.5",
                "(a : String) (b : Option Rat)",
                vec![
                    Type::Choice(["free", "team"].map(|plan| Value::Text(plan.into())).into()),
                    optional(
                        Type::Choice(["-1", "0.5"].map(|one| number(one, true)).into()),
                        false,
                        true,
                    ),
                ],
            ),
            (
                "a: 1 | -20",
                "(a : Int)",
                vec![Type::Choice(
                    ["1", "-20"].map(|one| number(one, false)).into(),
                )],
            ),
            (
                "a: number | null",
                "(a : Option Int)",
                vec![optional(whole(), true, false)],
            ),
            (
                "a?: string | null",
                "(a : Option String)",
                vec![optional(Type::Text, true, true)],
            ),
            ("a = 1", "(a : Int)", vec![whole()]),
            (
                "a = 1",
                "(a : Option Int)",
                vec![optional(whole(), false, true)],
            ),
            (
                "a: (number | null)[]",
                "(a : List (Option Rat))",
                vec![list(optional(Type::Decimal, true, false))],
            ),
            (
                "a: Imported, b: number | string",
                "(a : Array Int) (b : Rat)",
                vec![list(whole()), Type::Decimal],
            ),
            (
                "a: Imported, b",
                ": Option Int → Bool → Int",
                vec![optional(whole(), true, false), Type::Bool],
            ),
            (
                "{ net }: { net: number; note?: string; more: Imported }",
                "(o : Order)",
                vec![order(optional(Type::Text, false, true))],
            ),
            (
                "a: Imported[]",
                "(a : List Order)",
                vec![list(order(optional(Type::Text, true, false)))],
            ),
        ] {
            assert_eq!(types(function, model), Ok(expected), "{function}");
        }
    }

    #[test]
    fn learns_which_numbers_are_dates() {
        let dates = ["sent".to_string(), "net".to_string(), "c".to_string()];
        let function = "{ net }: Imported, sent?: Imported, b: Imported, c: number";
        let model = "(o : Order) (sent : Option Int) (b : Int) (c : Int)";
        let found = types_with(function, model, &dates).unwrap();
        let whole = Type::Int(Integer::Safe);
        let Type::Object { fields, .. } = &found[0] else {
            panic!("{found:?}");
        };
        assert_eq!(fields[0], ("net".to_string(), Type::Date));
        // `c` is known to be a number.
        assert_eq!(
            found[1..],
            [optional(Type::Date, false, true), whole.clone(), whole]
        );
    }

    #[test]
    fn says_whether_the_model_or_the_function_is_the_problem() {
        for (function, model, expected) in [
            (
                "a: number",
                "(a : Nat)",
                "`a: number` of `f` must be `Int`, or `Rat` if it can have decimals, in the model, not `Nat`",
            ),
            (
                "a: number | null",
                "(a : Int)",
                "must be an `Option`, because it can be missing, in the model, not `Int`",
            ),
            (
                "a?: number",
                "(a : Int)",
                "must be an `Option`, because it can be missing, in",
            ),
            (
                "a: number[]",
                "(a : List (Option (Int)))",
                "must be `Int`, or `Rat`",
            ),
            ("a: string", "(a : Int)", "must be `String` in the model"),
            ("a: Plan", "(a : Plan)", "must be `String` in the model"),
            ("a: 1 | 0.5", "(a : Int)", "must be `Rat` in the model"),
            (
                "a: Date",
                "(a : Rat)",
                "must be `Int`, for the milliseconds since 1970, in",
            ),
            (
                "a: { net: number }",
                "(a : Int)",
                "must be a `structure` with the same fields",
            ),
            (
                "a: { net: number }",
                "(a : Order)",
                "`Order` has the field `note`, which the type in the code does not have",
            ),
            (
                "a: { net: string, note?: string }",
                "(a : Order)",
                "the field `net` of `Order` must be `String` in the model, not `Int`",
            ),
            (
                "a: number, b: number",
                "(a : Int)",
                "`f` must have the 2 parameters of the function `f`, but it has 1",
            ),
        ] {
            match types(function, model) {
                Err(Unfit::Model(message)) => assert!(message.contains(expected), "{message}"),
                other => panic!("{function}: {other:?}"),
            }
        }
        for (function, model, expected) in [
            (
                "a: Imported",
                "(a : Shape)",
                "for its parameter `a: Imported`",
            ),
            (
                "...a: number[]",
                "(a : List Int)",
                "it takes `...a: number[]`",
            ),
        ] {
            match types(function, model) {
                Err(Unfit::Function(message)) => assert!(message.contains(expected), "{message}"),
                other => panic!("{function}: {other:?}"),
            }
        }
    }
}
