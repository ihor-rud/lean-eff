import Eff

inductive Console : Type → Type _ where
  | mkPrint : String → Console Unit

def Console.print [Elem Console εs] : String → Eff εs Unit :=
  Eff.lift ∘ Console.mkPrint

def handle_console [elem : Elem IO εs] : Console α → (α → Eff εs β) → Eff εs β
  | .mkPrint text, cont => Eff.lift (IO.println text) >>= cont

inductive DB : Type → Type _ where
  | mkStore : String → String → DB Unit
  | mkLoad : String → DB (Option String)

def DB.store [Elem DB εs] (k : String) (v : String) : Eff εs Unit :=
  Eff.lift (DB.mkStore k v)

def DB.load [Elem DB εs] (k : String) : Eff εs (Option String) :=
  Eff.lift (DB.mkLoad k)

def handle_db [elem : Elem IO εs] : DB α → (α → Eff εs β) → Eff εs β
  | .mkStore k v, cont => Eff.lift (IO.println s!"storing = {k} {v}") >>= cont
  | .mkLoad k, cont => Eff.lift (do
    IO.println s!"loading {k}"
    pure $ some "foo") >>= cont

def program: Eff [Console, DB, IO] Unit :=
  do
    Console.print "Console works!"
    DB.store "10" "20"
    let v <- DB.load "10"
    Console.print s!"{v}"

def main : IO Unit :=
  let eff: Eff [DB, IO] Unit := Eff.handle Free.pure handle_console program
  let eff: Eff [IO] Unit := Eff.handle Free.pure handle_db eff
  Eff.run1 eff
