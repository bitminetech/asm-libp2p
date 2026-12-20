import Proofs.PeerScoreARM64View
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def savedValue (c : Call) (s : State) : Nat → Word
  | 0 => s.readReg64 .x29
  | 1 => c.caller
  | 2 => s.readReg64 .x19
  | 3 => s.readReg64 .x20
  | 4 => s.readReg64 .x21
  | 5 => s.readReg64 .x22
  | 6 => s.readReg64 .x23
  | 7 => s.readReg64 .x24
  | 8 => s.readReg64 .x25
  | 9 => s.readReg64 .x26
  | 10 => s.readReg64 .x27
  | 11 => s.readReg64 .x28
  | _ => 0

def Saved (c : Call) (s : State) (m : Memory) (n : Nat) :=
  ∀ j < n, m.read64 (c.frame+word (8*j)) = savedValue c s j

abbrev Slots (c : Call) (s : State) (m : Memory) := Saved c s m 12

theorem Call.apartAt (c : Call) {j k : Nat} (h : j < k) (hi : k < 160) :
    c.frame+word k ≠ c.frame+word j := by
  intro bad
  have same : word k = word j := by simpa using bad
  have eq := congrArg BitVec.toNat same
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at eq
  omega

theorem Saved.next (e : Boundary c s) {k : Nat} (h : Saved c s m k) (hi : k < 12) :
    Saved c s (m.write64 (c.frame+word (8*k)) (savedValue c s k)) (k+1) := by
  intro j hj
  by_cases a : j = k
  · subst j; exact RandomBlock.store_load _ _ _
  rw [savedWord e _ _ _ _ (c.localAt _ (by omega) (by omega)) (c.localAt _ (by omega) (by omega))
    (c.apartAt (by omega) (by omega))]
  exact h j (by omega)

theorem Saved.scratch (e : Boundary c s) (h : Slots c s m) (k : Nat)
    (lo : 96 ≤ k) (hi : k < 160) (al : k % 8 = 0) (v : Word) :
    Slots c s (m.write64 (c.frame+word k) v) := by
  intro j hj
  rw [savedWord e _ _ _ _ (c.localAt k hi al) (c.localAt (8*j) (by omega) (by omega))
    (c.apartAt (by omega) hi)]
  exact h j hj

structure Held (c : Call) (s t : State) : Prop where
  live : t.status = .Running
  frame : Same c s t.mem
  keep : kept s t
  saved : Slots c s t.mem

structure At (c : Call) (s t : State) (ip : Word) : Prop extends Held c s t where
  ipAt : t.pc = ip
  stack : t.sp = c.frame

theorem kept.trans (a : kept s t) (b : kept t u) : kept s u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,fun j lo hi => (b.2.2 j lo hi).trans (a.2.2 j lo hi)⟩

structure Context (c : Call) (t : State) : Prop where
  state : t.readReg64 .x27 = c.a.state
  peer : t.readReg64 .x19 = c.a.peer
  now : t.readReg64 .x23 = c.a.q.now
  output : t.readReg64 .x26 = c.a.output

structure Cursor (c : Call) (t : State) (i : Nat) : Prop extends Context c t where
  index : t.readReg64 .x20 = word c.a.index
  topic : t.readReg64 .x21 = word i
  limit : t.readReg64 .x22 = word c.a.q.topicCount

structure Active (c : Call) (t : State) (i : Nat) : Prop extends Cursor c t i where
  params : t.readReg64 .x24 = c.a.params i
  cell : t.readReg64 .x25 = c.a.cell i

end Libp2p.PeerScore.ARM64
