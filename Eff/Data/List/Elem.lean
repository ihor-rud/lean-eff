class inductive Elem : α → List α → Type _ where
  | zero : Elem x (x :: xs)
  | succ : Elem x xs → Elem x (y :: xs)

instance : Elem x (x :: xs) :=
  .zero

instance [prev: Elem x xs] : Elem x (y :: xs) :=
  prev.succ
