import Models.PeerScoreX86_64ABI
namespace Libp2p.PeerScore.X86_64
open X86
open VarintPut.X86_64 (Observation)

def Readable (c : Call) (a : Word) (n : Nat) :=
  (n = 8 ∧ (c.localWord a ∨ a = c.frame-8 ∨ a = c.stack)) ∨ c.a.readable a n

def Writable (c : Call) (a : Word) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.frame-8)

def AllIn {α : Type} (p : α → Prop) (xs : List α) := ∀ x ∈ xs, p x

def Allowed (c : Call) (o : Observation) :=
  (match o.read with | some (a,n) => Readable c a n | none => True) ∧
  (match o.write with | some (a,n) => Writable c a n | none => True)

def LeafAllowed (c : Call) (o : Bool × Word × Nat) :=
  if o.1 then Writable c o.2.1 o.2.2 else Readable c o.2.1 o.2.2

def Event.allowed (c : Call) : Event → Prop
  | .localStep e | .ip e => Allowed c e
  | .index e | .parameters e | .pair e => AllIn (LeafAllowed c) e.2

def Safe (c : Call) := AllIn (Event.allowed c)

end Libp2p.PeerScore.X86_64
