/// Appended by auto-lean to a copy of the source file, where private functions can
/// be called too. `run CASES START` makes the calls in the file CASES from line START
/// on; a line has a function name and its arguments, separated by spaces. For each
/// call one line is printed and flushed:
///
///     @auto-lean INDEX MICROSECONDS OUTCOME TEXT
///
/// where OUTCOME is `value`, `fail` (a panic) or `skip` (the result cannot be compared).
pub mod __auto_lean {
    use std::io::Write as _;

    const MAX_TEXT: usize = 10_000;
    /// The main thread has 1 MB on Windows and 8 MB on most other systems.
    const STACK: usize = 8 << 20;

    /// The arguments of one call, read from left to right.
    pub struct Arguments<'a>(std::str::Split<'a, char>);

    impl Arguments<'_> {
        /// The type comes from the parameter the value is passed to.
        pub fn next<T: Argument>(&mut self) -> T {
            T::read(self.0.next().expect("an argument"))
        }
    }

    pub trait Argument {
        fn read(text: &str) -> Self;
    }

    /// Writes the same text the Lean side prints for the corresponding value.
    pub trait Show {
        fn show(&self, out: &mut String);
        /// Lean reads `(a, (b, c))` and `(a, b, c)` as the same value.
        fn show_last(&self, out: &mut String) {
            self.show(out);
        }
    }

    macro_rules! simple {
        ($($type:ty)*) => {$(
            impl Argument for $type {
                fn read(text: &str) -> Self {
                    text.parse().expect("a valid argument")
                }
            }
            impl Show for $type {
                fn show(&self, out: &mut String) {
                    out.push_str(&self.to_string());
                }
            }
        )*};
    }
    simple!(u8 u16 u32 u64 u128 usize i8 i16 i32 i64 i128 isize bool);

    impl<T: Argument> Argument for Vec<T> {
        fn read(text: &str) -> Self {
            let items = text.trim_matches(['[', ']']);
            items
                .split(',')
                .filter(|item| !item.is_empty())
                .map(T::read)
                .collect()
        }
    }

    impl<T: Show> Show for [T] {
        fn show(&self, out: &mut String) {
            out.push('[');
            for (index, item) in self.iter().enumerate() {
                if out.len() > MAX_TEXT {
                    break;
                }
                if index > 0 {
                    out.push_str(", ");
                }
                item.show(out);
            }
            out.push(']');
        }
    }
    impl<T: Show, const N: usize> Show for [T; N] {
        fn show(&self, out: &mut String) {
            self[..].show(out);
        }
    }
    impl<T: Show> Show for Vec<T> {
        fn show(&self, out: &mut String) {
            self[..].show(out);
        }
    }
    impl<T: Show + ?Sized> Show for &T {
        fn show(&self, out: &mut String) {
            (**self).show(out);
        }
        fn show_last(&self, out: &mut String) {
            (**self).show_last(out);
        }
    }
    impl<T: Show> Show for Option<T> {
        fn show(&self, out: &mut String) {
            match self {
                Some(value) => value.show(out),
                None => out.push_str("none"),
            }
        }
    }
    impl<T: Show, E> Show for Result<T, E> {
        fn show(&self, out: &mut String) {
            match self {
                Ok(value) => value.show(out),
                Err(_) => out.push_str("none"),
            }
        }
    }
    macro_rules! tuple {
        ($($name:ident)*; $last:ident) => {
            impl<$($name: Show,)* $last: Show> Show for ($($name,)* $last,) {
                fn show(&self, out: &mut String) {
                    out.push('(');
                    self.show_last(out);
                    out.push(')');
                }
                #[allow(non_snake_case)]
                fn show_last(&self, out: &mut String) {
                    let ($($name,)* $last,) = self;
                    $($name.show(out); out.push_str(", ");)*
                    $last.show_last(out);
                }
            }
        };
    }
    tuple!(A; B);
    tuple!(A B; C);
    tuple!(A B C; D);

    /// `(&Returned(&value)).text()` picks `Shown` if the type can be shown and
    /// `NotShown` otherwise, because the latter needs one more reference.
    pub struct Returned<'a, T>(pub &'a T);
    pub trait Shown {
        fn text(&self) -> Result<String, String>;
    }
    impl<T: Show> Shown for Returned<'_, T> {
        fn text(&self) -> Result<String, String> {
            let mut out = String::new();
            self.0.show(&mut out);
            if out.len() > MAX_TEXT {
                return Err("a very long result".to_string());
            }
            Ok(out)
        }
    }
    pub trait NotShown {
        fn text(&self) -> Result<String, String>;
    }
    impl<T> NotShown for &Returned<'_, T> {
        fn text(&self) -> Result<String, String> {
            Err(format!("a result of type `{}`", std::any::type_name::<T>()))
        }
    }

    pub fn run() {
        std::panic::set_hook(Box::new(|_| {}));
        let calls = std::thread::Builder::new().stack_size(STACK).spawn(calls);
        calls.unwrap().join().unwrap();
    }

    fn calls() {
        let mut options = std::env::args().skip(1);
        let cases = std::fs::read_to_string(options.next().unwrap()).unwrap();
        let start = options.next().unwrap().parse().unwrap();
        println!("\n@auto-lean ready");
        for (index, case) in cases.lines().enumerate().skip(start) {
            let started = std::time::Instant::now();
            let result = std::panic::catch_unwind(|| {
                let mut words = case.split(' ');
                let name = words.next().unwrap();
                call(name, &mut Arguments(words))
            });
            let micros = started.elapsed().as_micros();
            let (outcome, text) = match result {
                Ok(Ok(text)) => ("value", text),
                Ok(Err(reason)) => ("skip", reason),
                Err(payload) => ("fail", message(&*payload)),
            };
            // The code may have printed something without ending the line.
            println!("\n@auto-lean {index} {micros} {outcome} {text}");
            let _ = std::io::stdout().flush();
        }
    }

    fn message(payload: &(dyn std::any::Any + Send)) -> String {
        let text = payload.downcast_ref::<String>().map(String::as_str);
        let text = text.or_else(|| payload.downcast_ref::<&str>().copied());
        let words = text.unwrap_or("a panic").split_whitespace();
        words.collect::<Vec<_>>().join(" ")
    }

    fn call(name: &str, arguments: &mut Arguments<'_>) -> Result<String, String> {
        match name {
            // CALLS
            _ => unreachable!(),
        }
    }
}
