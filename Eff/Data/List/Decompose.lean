import Eff.Data.List.Elem

class inductive Decompose : α → List α → List α → Type _ where
  | zero : Decompose x (x :: xs) xs
  | succ : Decompose x xs ys → Decompose x (y :: xs) (y :: ys)

instance : Decompose x (x :: xs) xs :=
  .zero

instance [prev: Decompose x xs ys] : Decompose x (y :: xs) (y :: ys) :=
  prev.succ

def Decompose.to_elem : Decompose x xs ys → Elem x xs
  | .zero => Elem.zero
  | .succ d => Elem.succ d.to_elem
