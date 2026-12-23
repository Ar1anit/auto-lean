//! Makes strings that a regular expression in the source accepts. Random strings hardly ever
//! end in `-draft` or look like `08:30`, so a model that is wrong about them would go unnoticed.

use super::inputs::Random;

/// How often something is repeated at most, beyond what it takes.
const MORE: usize = 3;
/// Longer strings are of no use.
const MAX_LENGTH: usize = 60;
/// Letters for `\p{L}` and the like.
const LETTERS: [char; 6] = ['a', 'k', 'Z', 'ä', 'ß', 'é'];

/// A part of a regular expression.
#[derive(Debug, Clone, PartialEq)]
enum Part {
    /// One of these characters.
    One(Vec<char>),
    /// One of these sequences.
    Either(Vec<Vec<Part>>),
    Repeated(Box<Part>, usize, usize),
}

/// Up to `count` different strings that match `pattern`, as it stands between the slashes.
/// None if there is something in it that this does not know.
pub(super) fn samples(pattern: &str, count: usize, random: &mut Random) -> Vec<String> {
    let mut reader = Reader(pattern.chars().collect::<Vec<_>>().into_iter().peekable());
    let Some(parts) = reader.alternatives().filter(|_| reader.0.peek().is_none()) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for _ in 0..4 * count {
        let mut text = String::new();
        write(&parts, &mut text, random);
        if text.len() <= MAX_LENGTH && !text.is_empty() && !found.contains(&text) {
            found.push(text);
        }
        if found.len() == count {
            break;
        }
    }
    found
}

fn write(part: &Part, text: &mut String, random: &mut Random) {
    match part {
        Part::One(chars) if chars.is_empty() => {}
        Part::One(chars) => text.push(chars[random.below(chars.len())]),
        Part::Either(sequences) => {
            let sequence = &sequences[random.below(sequences.len())];
            sequence.iter().for_each(|part| write(part, text, random));
        }
        Part::Repeated(part, least, most) => {
            for _ in 0..least + random.below(most - least + 1) {
                write(part, text, random);
            }
        }
    }
}

struct Reader(std::iter::Peekable<std::vec::IntoIter<char>>);

impl Reader {
    fn skip(&mut self, wanted: char) -> bool {
        self.0.next_if_eq(&wanted).is_some()
    }

    /// Everything up to a closing bracket or the end.
    fn alternatives(&mut self) -> Option<Part> {
        let mut sequences = vec![Vec::new()];
        while let Some(&c) = self.0.peek() {
            if c == ')' {
                break;
            }
            if self.skip('|') {
                sequences.push(Vec::new());
                continue;
            }
            let part = self.part()?;
            let part = self.repeated(part)?;
            sequences.last_mut()?.push(part);
        }
        Some(Part::Either(sequences))
    }

    fn part(&mut self) -> Option<Part> {
        let nothing = Part::One(Vec::new());
        Some(match self.0.next()? {
            '^' | '$' => nothing,
            '.' => Part::One(vec!['x', '7', ' ']),
            '[' => Part::One(self.class()?),
            '\\' => match self.0.next()? {
                'b' | 'B' => nothing,
                // The same text again, or a name
                '1'..='9' | 'k' => return None,
                c => Part::One(self.escaped(c)?),
            },
            '(' => {
                let mut looks_around = false;
                if self.skip('?') {
                    let is_name = self.skip('<');
                    match self.0.next()? {
                        ':' if !is_name => {}
                        '=' | '!' => looks_around = true,
                        _ if is_name => while self.0.next()? != '>' {},
                        _ => return None,
                    }
                }
                let inner = self.alternatives()?;
                if !self.skip(')') {
                    return None;
                }
                if looks_around { nothing } else { inner }
            }
            '*' | '+' | '?' => return None,
            c => Part::One(vec![c]),
        })
    }

    fn repeated(&mut self, part: Part) -> Option<Part> {
        let (least, most) = match self.0.peek() {
            Some('*') => (0, None),
            Some('+') => (1, None),
            Some('?') => (0, Some(1)),
            Some('{') => {
                self.0.next();
                let mut numbers = String::new();
                loop {
                    match self.0.next()? {
                        '}' => break,
                        c => numbers.push(c),
                    }
                }
                let (least, most) = numbers.split_once(',').unwrap_or((&numbers, &numbers));
                let most = match most {
                    "" => None,
                    most => Some(most.parse().ok()?),
                };
                (least.parse().ok()?, most)
            }
            _ => return Some(part),
        };
        self.0.next_if(|c| matches!(c, '*' | '+' | '?'));
        // As few as possible
        self.skip('?');
        let most = most.unwrap_or(least + MORE).min(least + MORE);
        Some(Part::Repeated(Box::new(part), least, most.max(least)))
    }

    /// The characters between `[` and `]`, or some others for `[^...]`.
    fn class(&mut self) -> Option<Vec<char>> {
        let is_negative = self.skip('^');
        let mut chars: Vec<char> = Vec::new();
        loop {
            let c = match self.0.next()? {
                ']' => break,
                '\\' => {
                    let c = self.0.next()?;
                    chars.extend(if c == 'b' { vec![] } else { self.escaped(c)? });
                    continue;
                }
                c => c,
            };
            if !self.skip('-') {
                chars.push(c);
                continue;
            }
            match self.0.peek() {
                Some(']') | None => chars.extend([c, '-']),
                Some('\\') => chars.extend([c, '-']),
                Some(_) => {
                    let last = self.0.next()?;
                    // The first, the last and some in between
                    let range: Vec<char> = (c..=last).collect();
                    chars.extend(range.iter().step_by(range.len().div_ceil(8).max(1)));
                    chars.extend(range.last());
                }
            }
        }
        if is_negative {
            let others = ['x', '7', ' ', '-', 'Z', '.', 'ä'];
            chars = others.into_iter().filter(|c| !chars.contains(c)).collect();
        }
        Some(chars)
    }

    /// The characters that `\d` and the like stand for.
    fn escaped(&mut self, c: char) -> Option<Vec<char>> {
        Some(match c {
            'd' => ('0'..='9').collect(),
            'w' => vec!['a', 'k', 'Z', '0', '7', '_'],
            's' => vec![' ', ' ', '\t'],
            'D' | 'S' => vec!['a', 'x', '-'],
            'W' => vec![' ', '-', '.'],
            'n' => vec!['\n'],
            't' => vec!['\t'],
            'r' => vec!['\r'],
            'p' | 'P' => {
                let mut name = String::new();
                if self.skip('{') {
                    while let Some(c) = self.0.next().filter(|c| *c != '}') {
                        name.push(c);
                    }
                }
                match (c, name.chars().next()) {
                    ('p', Some('L' | 'A' | 'S')) => LETTERS.to_vec(),
                    ('p', Some('N')) => vec!['0', '7'],
                    ('p', Some('E')) => vec!['🙂'],
                    ('p', _) => vec!['.', '-'],
                    _ => vec![' ', '-'],
                }
            }
            'u' | 'x' => {
                let mut digits = String::new();
                if self.skip('{') {
                    while let Some(c) = self.0.next().filter(|c| *c != '}') {
                        digits.push(c);
                    }
                } else {
                    let count = if c == 'u' { 4 } else { 2 };
                    digits.extend((0..count).map_while(|_| self.0.next()));
                }
                vec![char::from_u32(u32::from_str_radix(&digits, 16).ok()?)?]
            }
            c if c.is_ascii_alphanumeric() => return None,
            c => vec![c],
        })
    }
}

#[cfg(test)]
mod tests {
    use regex::Regex;

    use super::*;

    #[test]
    fn samples_match_the_pattern() {
        for pattern in [
            "-(staging|local)$",
            r"^\d{2}:\d{2}$",
            r"^[A-Z][a-z-]*(?:\s+[\w.]+)?$",
            r"[^\d\s]{2,4}x?",
            r"(?<year>\d{4})-(0[1-9]|1[0-2])\b",
            r"^\s*(\d+)([.,]\d+)?\s*%",
            r"\p{L}+[\]\\/-]\.",
            r"a{3}|b{2,}|c{0,1}d+?",
            r"\x41\u0042",
        ] {
            let found = samples(pattern, 6, &mut Random::new(1));
            assert!(!found.is_empty(), "{pattern}");
            let regex = Regex::new(&pattern.replace(r"\u0042", "B")).unwrap();
            for text in &found {
                assert!(regex.is_match(text), "{text:?} does not match {pattern}");
            }
        }
        let endings = samples("-(staging|local)$", 6, &mut Random::new(1));
        assert_eq!(endings.len(), 2, "{endings:?}");
        // What it looks around for does not belong to the text.
        let found = samples("a(?=b)(?!c)(?<=a)b", 2, &mut Random::new(1));
        assert_eq!(found, ["ab"]);
    }

    #[test]
    fn gives_up_on_what_it_does_not_know() {
        for pattern in [r"(a)\1", "(a", "a)", "[a", "*a", r"\q", ""] {
            let found = samples(pattern, 3, &mut Random::new(1));
            assert!(found.is_empty(), "{pattern}: {found:?}");
        }
    }
}
