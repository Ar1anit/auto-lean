namespace AutoLeanCompare

/-- Canonical text of a result. `signed` decides how a `BitVec` is read. -/
class Text (α : Type) where
  text : (signed : Bool) → α → String
  /-- The text without the parentheses of a tuple, so that `(a, (b, c))` prints as `(a, b, c)`. -/
  inner : (signed : Bool) → α → String := text

instance : Text Nat := { text := fun _ x => toString x }
instance : Text Int := { text := fun _ x => toString x }
instance : Text Bool := { text := fun _ x => toString x }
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

/-- A list argument, for a model that takes either a `List` or an `Array`. -/
class Seq (α : outParam Type) (σ : Type) where
  seq : List α → σ
instance {α : Type} : Seq α (List α) := ⟨id⟩
instance {α : Type} : Seq α (Array α) := ⟨List.toArray⟩

/-- Prints the result for one input. The line is put together here because nothing
the spec declares, such as its own `ToString Nat`, has any effect up here. -/
def report {α : Type} [Text α] (index : Nat) (signed : Bool) (result : α) : IO Unit :=
  IO.println s!"@auto-lean {index} {Text.text signed result}"

end AutoLeanCompare

#eval! IO.println "@auto-lean ready"
