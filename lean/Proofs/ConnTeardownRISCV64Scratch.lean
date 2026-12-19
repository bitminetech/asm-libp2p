import Proofs.ConnTeardownRISCV64Enter
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem Slots.retain (h : Slots c s m)
    (unchanged : ∀ j : Nat, 8 ≤ j → j < 56 → j % 8 = 0 →
      n.read64 (c.frame+word j) = m.read64 (c.frame+word j)) : Slots c s n := by
  constructor
  · exact (unchanged 8 (by decide) (by decide) (by decide)).trans h.link
  · exact (unchanged 16 (by decide) (by decide) (by decide)).trans h.state
  · exact (unchanged 24 (by decide) (by decide) (by decide)).trans h.actions
  · exact (unchanged 32 (by decide) (by decide) (by decide)).trans h.time
  · exact (unchanged 40 (by decide) (by decide) (by decide)).trans h.reason
  · exact (unchanged 48 (by decide) (by decide) (by decide)).trans h.offset

theorem Slots.scratch (e : Boundary c p s) (h : Slots c s m) (k : Nat) (lo : 56 ≤ k) (hi : k < 240)
    (al : k % 8 = 0) (v : Word) : Slots c s (m.write64 (c.frame+word k) v) := by
  apply h.retain
  intro j l u a
  apply savedWord e _ _ _ _ ⟨k,by omega,hi,al,rfl⟩ ⟨j,l,by omega,a,rfl⟩
  intro bad
  have same : word k = word j := by simpa using bad
  have eq := congrArg BitVec.toNat same
  simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at eq
  omega

theorem Slots.edit (e : Boundary c p s) (h : Slots c s m) (w : c.a.editWord x) (v : Word) :
    Slots c s (m.write64 x v) := by
  apply h.retain
  intro j l u a
  exact (keepStore m v (fun y hx hy => e.stackApart y
    (e.slot _ ⟨j,l,by omega,a,rfl⟩ y hy)
    (Args.writesData (Args.edit e.geometry w hx)))).whole

theorem Same.advance (h : Same c p s t) (base : Word) (i : Fin 213) (reg : Register)
    (v : RegisterType reg) : Same c p s (advanceRegister base i t reg v) :=
  fun y hy outside => h y hy outside

end Libp2p.ConnTeardown.RISCV64
