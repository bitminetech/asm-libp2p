import Models.PeerScoreARM64ABI
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def Readable (c : Call) (a : Word) (n : Nat) :=
  (n = 8 ∧ c.localWord a) ∨ c.a.readable a n

def Allowed (c : Call) : Access → Prop
  | .read a n => Readable c a n
  | .write a n => n = 8 ∧ c.writable a

def IpAllowed (c : Call) : IpCount.ARM64.Access → Prop
  | .read a n => Readable c a n
  | .write a n => n = 8 ∧ c.localWord a

def LeafAllowed (c : Call) : Option (Word × Nat) → Prop
  | none => True
  | some (a,n) => Readable c a n

def AllIn {α : Type} (p : α → Prop) (xs : List α) := ∀ x ∈ xs, p x

def Event.allowed (c : Call) : Event → Prop
  | .localStep e => AllIn (Allowed c) e.2
  | .ip e => AllIn (IpAllowed c) e.2
  | .index e | .parameters e | .pair e => LeafAllowed c e.2

def Safe (c : Call) := AllIn (Event.allowed c)

end Libp2p.PeerScore.ARM64
