namespace AutoLeanCompare

/-- Canonical text of a result. `signed` decides how a `BitVec` is read. -/
class Text (α : Type) where
  text : (signed : Bool) → α → String
  /-- The text without the parentheses of a tuple, so that `(a, (b, c))` prints as `(a, b, c)`. -/
  inner : (signed : Bool) → α → String := text

instance : Text Nat := { text := fun _ x => toString x }
instance : Text Int := { text := fun _ x => toString x }
instance : Text Bool := { text := fun _ x => toString x }
/-- Always with a denominator, so that `5/1` can be told from the `Int` 5. -/
instance : Text Rat := { text := fun _ x => toString x.num ++ "/" ++ toString x.den }
instance : Text String where
  text _ x :=
    let escape (c : Char) : List Char :=
      if c = '"' || c = '\\' then ['\\', c] else if c = '\n' then ['\\', 'n'] else [c]
    "\"" ++ String.ofList (x.toList.flatMap escape) ++ "\""
instance : Text UInt8 := { text := fun _ x => toString x.toNat }
instance : Text UInt16 := { text := fun _ x => toString x.toNat }
instance : Text UInt32 := { text := fun _ x => toString x.toNat }
instance : Text UInt64 := { text := fun _ x => toString x.toNat }
instance : Text USize := { text := fun _ x => toString x.toNat }
instance : Text Int8 := { text := fun _ x => toString x.toInt }
instance : Text Int16 := { text := fun _ x => toString x.toInt }
instance : Text Int32 := { text := fun _ x => toString x.toInt }
instance : Text Int64 := { text := fun _ x => toString x.toInt }
instance : Text ISize := { text := fun _ x => toString x.toInt }
instance {n : Nat} : Text (BitVec n) :=
  { text := fun signed x => if signed then toString x.toInt else toString x.toNat }
instance {α : Type} [Text α] : Text (List α) :=
  { text := fun s xs => "[" ++ ", ".intercalate (xs.map (Text.text s)) ++ "]" }
instance {α : Type} [Text α] : Text (Array α) :=
  { text := fun s xs => "[" ++ ", ".intercalate (xs.toList.map (Text.text s)) ++ "]" }
instance {α : Type} [Text α] : Text (Option α) :=
  { text := fun s x => match x with | none => "none" | some x => Text.text s x }
instance {ε α : Type} [Text α] : Text (Except ε α) :=
  { text := fun s x => match x with | .error _ => "none" | .ok x => Text.text s x }
instance {α β : Type} [Text α] [Text β] : Text (α × β) where
  text s x := "(" ++ Text.text s x.1 ++ ", " ++ Text.inner s x.2 ++ ")"
  inner s x := Text.text s x.1 ++ ", " ++ Text.inner s x.2

/-- A result that only counts if the input meets the precondition of the model. -/
inductive Within (α : Type) where
  | inside (result : α)
  | outside

def within {α : Type} (meets : Bool) (result : Unit → α) : Within α :=
  if meets then .inside (result ()) else .outside

instance {α : Type} [Text α] : Text (Within α) :=
  { text := fun s x => match x with | .inside result => Text.text s result | .outside => "outside" }

/-- An object, without the fields that have no value. -/
def object (fields : List (String × String)) : String :=
  let present := fields.filter fun field => field.2 != "none"
  "{" ++ ", ".intercalate (present.map fun field => field.1 ++ ": " ++ field.2) ++ "}"

/-- Reads a value from the words that follow. For many values, this is much faster than
having Lean elaborate them. -/
class Arg (α : Type) where
  read : List String → α × List String

def number (word : String) : Int := word.toInt?.getD 0
def one {α : Type} (value : String → α) : List String → α × List String
  | word :: rest => (value word, rest)
  | [] => (value "", [])

instance : Arg Int := ⟨one number⟩
instance : Arg Nat := ⟨one fun word => (number word).toNat⟩
instance : Arg Bool := ⟨one fun word => word == "true"⟩
/-- In billionths. -/
instance : Arg Rat := ⟨one fun word => (number word : Rat) / 1000000000⟩
/-- As the numbers of the characters: `t104.105.` is `hi`. -/
instance : Arg String := ⟨one fun word =>
  let step := fun (chars, code) c =>
    if c = 't' then (chars, code)
    else if c = '.' then (Char.ofNat code :: chars, 0)
    else (chars, code * 10 + (c.toNat - '0'.toNat))
  String.ofList (word.toList.foldl step ([], 0)).1.reverse⟩
instance : Arg UInt8 := ⟨one fun word => .ofInt (number word)⟩
instance : Arg UInt16 := ⟨one fun word => .ofInt (number word)⟩
instance : Arg UInt32 := ⟨one fun word => .ofInt (number word)⟩
instance : Arg UInt64 := ⟨one fun word => .ofInt (number word)⟩
instance : Arg USize := ⟨one fun word => .ofInt (number word)⟩
instance : Arg Int8 := ⟨one fun word => .ofInt (number word)⟩
instance : Arg Int16 := ⟨one fun word => .ofInt (number word)⟩
instance : Arg Int32 := ⟨one fun word => .ofInt (number word)⟩
instance : Arg Int64 := ⟨one fun word => .ofInt (number word)⟩
instance : Arg ISize := ⟨one fun word => .ofInt (number word)⟩
instance {n : Nat} : Arg (BitVec n) := ⟨one fun word => .ofInt n (number word)⟩
instance {α : Type} [Arg α] : Arg (Option α) where
  read
    | "none" :: rest => (none, rest)
    | words => let (value, rest) := Arg.read words; (some value, rest)

/-- Values up to the closing bracket, or all that are left. -/
partial def readAll {α : Type} [Arg α] : List String → List α × List String
  | "]" :: rest => ([], rest)
  | [] => ([], [])
  | words =>
    let (value, rest) := Arg.read words
    let (values, rest) := readAll rest
    (value :: values, rest)

instance {α : Type} [Arg α] : Arg (List α) := ⟨fun words => readAll words.tail⟩
instance {α : Type} [Arg α] : Arg (Array α) where
  read words := let (values, rest) := readAll words.tail; (values.toArray, rest)

/-- A list argument, for a model that takes either a `List` or an `Array`. -/
class Seq (α : outParam Type) (σ : Type) where
  seq : List α → σ
instance {α : Type} : Seq α (List α) := ⟨id⟩
instance {α : Type} : Seq α (Array α) := ⟨List.toArray⟩

/-- Prints the result for one input. The line is put together here because nothing
the spec declares, such as its own `ToString Nat`, has any effect up here. -/
def report {α : Type} [Text α] (index : Nat) (signed : Bool) (result : α) : IO Unit :=
  IO.println s!"@auto-lean {index} {Text.text signed result}"

/-- Calls a function with arguments that are read from the words. -/
class Call (φ : Type) where
  call : (signed : Bool) → φ → List String → String × List String
instance {α : Type} [Text α] : Call α := ⟨fun signed x words => (Text.text signed x, words)⟩
instance {α β : Type} [Arg α] [Call β] : Call (α → β) where
  call signed f words := let (x, rest) := Arg.read words; Call.call signed (f x) rest

/-- The results for inputs that follow one another. -/
def rows {φ : Type} [Call φ] (signed : Bool) (f : φ) (count : Nat) (words : String) :
    List String := Id.run do
  let mut words := words.splitOn " "
  let mut results := []
  for _ in [0:count] do
    let (result, rest) := Call.call signed f words
    words := rest
    results := result :: results
  results.reverse

/-- Prints one mark for each of many inputs. -/
def reportMarks (index : Nat) (marks : List String) : IO Unit :=
  IO.println s!"@auto-lean {index} {String.join marks}"

/-- The results for every value of one parameter. -/
def each {α : Type} [Arg α] (results : α → List String) (values : String) : List String :=
  (readAll (values.splitOn " ")).1.flatMap results

/-- Prints the results for many inputs, which have consecutive numbers. -/
def reportAll (first : Nat) (results : List String) : IO Unit := do
  let mut index := first
  for result in results do
    IO.println s!"@auto-lean {index} {result}"
    index := index + 1

end AutoLeanCompare

#eval! IO.println "@auto-lean ready"
