import Eff.Data.List.Elem
import Eff.Data.List.Subset
import Eff.Data.List.Decompose

inductive OpenUnion : {α : Type u} → List (α → Sort v) → α → Sort _ where
  | mk [elem: Elem ε εs] : (x : ε α) → OpenUnion εs α

def OpenUnion.prj1 : OpenUnion [ε] α → ε α
  | .mk (elem := .zero) x => x

def OpenUnion.prj [prf : Elem ε εs] : OpenUnion εs α → Option (ε α)
  | .mk (elem := elem) x => match ε, elem, prf with
    | _, .zero, .zero => some x
    | _, .zero, .succ _ => none
    | _, .succ _, .zero => none
    | _, .succ elem', .succ _ => prj (.mk (elem := elem') x)

def OpenUnion.weaken1 : OpenUnion xs α → OpenUnion (x :: xs) α
  | .mk (elem := elem) x => .mk (elem := elem.succ) x

def OpenUnion.weaken [prf : MySubset xs ys] : OpenUnion xs α → OpenUnion ys α
  | .mk (elem := elem) x => .mk (elem := prf.lemma_subset elem) x

def OpenUnion.decomp [prf : Decompose ε εs nεs] : OpenUnion εs α → (OpenUnion nεs α) ⊕ (ε α)
  | .mk (elem := elem) x => match ε, elem, prf with
    | _, .zero, .zero => .inr x
    | _, .zero, .succ _ => .inl $ .mk x
    | _, .succ _, .zero => .inl $ .mk x
    | _, .succ elem', .succ _ => Sum.map weaken1 id $ decomp (.mk (elem := elem') x)
