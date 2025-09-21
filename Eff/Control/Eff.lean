import Eff.Data.List.Elem
import Eff.Data.List.Union
import Eff.Data.List.Subset
import Eff.Data.List.Decompose
import Eff.Control.Free

abbrev Eff es := Free (OpenUnion es)

def Eff.lift [elem: Elem ε εs] (x: ε α) : Eff εs α :=
  Free.lift (OpenUnion.mk x)

def Eff.run1 [Pure ε] [Bind ε] : Eff [ε] α → ε α
  | .pure x => pure x
  | .bind mval cont => bind (mval.prj1) (fun a => run1 (cont a))

def Eff.weaken1 : Eff es α → Eff (e :: es) α
  | .pure x => pure x
  | .bind mval cont => .bind (mval.weaken1) (fun a => weaken1 (cont a))

def Eff.weaken [prf : MySubset xs ys] : Eff xs α → Eff ys α
  | .pure x => pure x
  | .bind mval cont => .bind (mval.weaken) (fun a => weaken (cont a))

def Eff.handle
  [prf : Decompose ε εs nεs]
  (fval : α → Eff nεs β)
  (fcont : {x : Type u} → ε x → (x → Eff nεs β) → Eff nεs β)
  : Eff εs α → Eff nεs β
  | .pure x => fval x
  | .bind mval cont =>
    let cont' := fun a => handle fval fcont (cont a)
    match OpenUnion.decomp mval with
      | .inl y => bind (Free.lift y) cont'
      | .inr y => fcont y cont'

def Eff.intercept
  [elem : Elem ε εs]
  (fval : α → Eff εs α)
  (fcont : {x : Type u} → ε x → (x → Eff εs α) → Eff εs α)
  : Eff εs α → Eff εs α
  | .pure x => fval x
  | .bind mval cont =>
    let cont' := fun a => intercept fval fcont (cont a)
    match OpenUnion.prj mval with
      | .some y => fcont y cont'
      | .none => bind (Free.lift mval) cont'

def Eff.reinterpret
  [prf : Decompose ε εs nεs ]
  (fval : α → Eff (ε' :: nεs) α)
  (fcont : {x : Type u} → ε x → (x → Eff (ε' :: nεs) α) → Eff (ε' :: nεs) α)
  : Eff εs α → Eff (ε' :: nεs) α
  | .pure x => fval x
  | .bind mval cont =>
    let cont' := fun a => reinterpret fval fcont (cont a)
    match OpenUnion.decomp mval with
      | .inl y => bind (Free.lift $ OpenUnion.weaken1 y) cont'
      | .inr y => fcont y cont'
