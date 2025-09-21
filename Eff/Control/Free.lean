inductive Free (ε : Type u → Type v) (α : Type u) where
  | pure : α → Free ε α
  | bind : ε β → (β → Free ε α) → Free ε α

instance : Pure (Free ε) where
  pure := Free.pure

def Free.map (f : α → β) (eff : Free ε α) : Free ε β :=
  match eff with
    | .pure a => .pure (f a)
    | .bind mval mcont => .bind mval (fun a => map f (mcont a))

def Free.bindrecur (eff : Free ε α) (cont : α → Free ε β) : Free ε β :=
  match eff with
    | .pure a => cont a
    | .bind mval mcont => .bind mval (fun a => bindrecur (mcont a) cont)

instance : Bind (Free ε) where
  bind := Free.bindrecur

instance : Monad (Free ε) where
  map := Free.map

def Free.lift (mval : ε α) : Free ε α :=
  .bind mval pure
