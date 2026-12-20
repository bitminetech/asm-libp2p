import Proofs.MplexFrameARM64Scratch

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem nestedStack (h : c.nested x) : c.stackBytes x := covers.within h (by decide)

def Beyond (c : Call) (m n : Arm64.Memory) :=
  ∀ x, ¬(c.nested x ∨ c.a.writes x) → n.read8 x = m.read8 x

theorem shield (e : Boundary c s) (h : Beyond c m n) (k : Nat)
    (slot : c.localWord (c.frame + word k)) (fit : k+8 ≤ 256) :
    n.read64 (c.frame + word k) = m.read64 (c.frame + word k) := by
  apply Unchanged.whole
  intro y hy
  apply h
  rintro (hn|hw)
  · exact e.splitStack y (hy.slice (by omega)) hn
  · exact e.stackApart _ (e.slot _ slot y hy) (Args.writesData hw)

theorem Slots.keep (e : Boundary c s) (f : Slots c s m) (h : Beyond c m n) :
    Slots c s n := by
  apply f.retain
  intro j lo hi a
  exact shield e h j ⟨j,lo,by omega,a,rfl⟩ (by omega)

theorem allPerm_congr {a b : Memory} (h : ∀ p, a.perm p = b.perm p)
    (p : BitVec 64) (n : Nat) (f : Option Perm → Bool) : a.allPerm f p n = b.allPerm f p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, h, ih]



end Libp2p.MplexFrame.ARM64
