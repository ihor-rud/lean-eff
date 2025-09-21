import Eff.Data.List.Elem

class inductive MySubset : List α → List α → Type _ where
  | nil : MySubset [] ys
  | cons : Elem x ys → MySubset xs ys → MySubset (x :: xs) ys

instance : MySubset [] ys :=
  .nil

instance [elem : Elem x ys] [prev: MySubset xs ys] : MySubset (x :: xs) ys :=
  .cons elem prev

abbrev MySubset.lemma_subset : MySubset xs ys → Elem x xs → Elem x ys
  | .cons elem _, .zero => elem
  | .cons _ subset, .succ elem => subset.lemma_subset elem
