import Proofs.IdxAddRISCV64Branches
import Proofs.IdxAddRISCV64Setup
import Proofs.IdxAddRISCV64Ops

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellRoom.RISCV64 (borrow)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

structure Invariant (t : Machine) (state : Address) (q : Request) (i : Nat) : Prop where
  index : t.regs.get? .x10 = some state
  slots : t.regs.get? .x11 = some (BitVec.ofNat 64 q.slots)
  value : t.regs.get? .x12 = some (q.value.setWidth 64)
  cursor : t.regs.get? .x14 = some (BitVec.ofNat 64 i)

theorem prepare {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} {cells : Cells} (b : Boundary p s base state query output stop q.slots)
    (inputs : Inputs p s state query q cells)
    {y : Address} (l : Live p s base t 15) (inv : Partial t state q y q.home 0) :
    ∃ u, Prefix p base stop state query output q.slots t [event base 15] u ∧
      Live p s base u 16 ∧ Invariant u state q q.home := by
  have eq : BitVec.ofNat 64 q.entry + 1#64 = q.value.setWidth 64 := by
    have h := inputs.valid.entryFits
    apply BitVec.eq_of_toNat_eq
    simp [Request.value, BitVec.toNat_setWidth]
    omega
  refine ⟨_, op15 b l inv.entry, l.written _ _ rfl rfl, ?_⟩
  constructor <;> simp (disch := decide) only [writeAdvanced, finishAt, prepared, read_put,
    read_put_other, inv.index, inv.slots, inv.rem, eq]

private theorem ptr_eq (state : Address) (i : Nat) :
    (BitVec.ofNat 64 i <<< (2 : Nat)) + state = slot state i := by
  rw [slot, BitVec.ofNat_mul, BitVec.shiftLeft_eq_mul_twoPow, BitVec.add_comm]
  rfl

theorem check {p : Placement} {s t : Machine} {base state query output stop : Address}
    {q : Request} {cells : Cells} (b : Boundary p s base state query output stop q.slots)
    (inputs : Inputs p s state query q cells)
    {i : Nat} (l16 : Live p s base t 16) (inv : Invariant t state q i) (bound : i < q.slots) :
    ∃ u, Prefix p base stop state query output q.slots t (checkTrace base state i) u ∧
      Live p s base u (if cells i = 0 then 24 else 20) ∧ Invariant u state q i ∧
      u.regs.get? .x16 = some (slot state i) := by
  let m16 := t
  have h16 := op16 b l16 inv.cursor
  let m17 := writeAdvanced base 16 m16 .x16 (BitVec.ofNat 64 i <<< (2 : Nat))
  have l17 : Live p s base m17 17 := l16.written .x16 _ rfl rfl
  have addr : m17.regs.get? .x10 = some state :=
    (read_written_other base 16 t .x10 .x16 (BitVec.ofNat 64 i <<< (2 : Nat)) (by decide) (by decide) (by decide)).trans inv.index
  have h17 := op17 b l17 (read_written_same base 16 m16 .x16 (BitVec.ofNat 64 i <<< (2 : Nat)) (by decide)) addr
  rw [ptr_eq] at h17
  let m18 := writeAdvanced base 17 m17 .x16 (slot state i)
  have l18 : Live p s base m18 18 := l17.written .x16 _ rfl rfl
  have aligned : (slot state i).toNat % 4 = 0 := by
    have h := b.stateAligned
    rw [slot, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have ptr : m18.regs.get? .x16 = some (slot state i) :=
    read_written_same base 17 m17 .x16 (slot state i) (by decide)
  have h18 := op18 b l18 ptr (.cell ⟨i,bound⟩) aligned
  rw [inputs.table i bound] at h18
  let m19 := writeAdvanced base 18 m18 .x15 ((cells i).setWidth 64)
  have l19 : Live p s base m19 19 := l18.written .x15 _ rfl rfl
  have h19 := op19 b l19 (read_written_same base 18 m18 .x15 ((cells i).setWidth 64) (by decide))
  have empty : (cells i).setWidth 64 = 0#64 ↔ cells i = 0 := by
    constructor
    · intro h
      have e := congrArg (fun a : Address => a.setWidth 32) h
      simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using e
    · intro h
      rw [h]
      rfl
  have path := h16.append (h17.append h18)
  by_cases h : cells i = 0
  · rw [if_pos (empty.mpr h)] at h19
    rw [if_pos h]
    refine ⟨_, path.append h19, ⟨stable_jump l19.stable, l19.same, pc_jumped _ _ _ _⟩, ?_, ?_⟩
    · constructor <;> rw [reg_jumped _ _ _ _ _ (by decide) (by decide)] <;>
        simp (disch := decide) only [m19,m18,m17,m16,writeAdvanced,finishAt,prepared,read_put_other,
          inv.index,inv.value,inv.slots,inv.cursor]
    · rw [reg_jumped _ _ _ _ _ (by decide) (by decide)]
      exact (read_written_other base 18 m18 .x16 .x15 ((cells i).setWidth 64) (by decide) (by decide) (by decide)).trans ptr
  · rw [if_neg (mt empty.mp h)] at h19
    rw [if_neg h]
    refine ⟨_, path.append h19, ⟨stable_fallthrough l19.stable, l19.same, ?_⟩, ?_, ?_⟩
    · rw [pc_fallen]
      change some (base + 52#64 + 2#64) = some (base + 54#64)
      rw [BitVec.add_assoc]
      rfl
    · constructor <;> rw [reg_fallen _ _ _ _ (by decide) (by decide)] <;>
        simp (disch := decide) only [m19,m18,m17,m16,writeAdvanced,finishAt,prepared,read_put_other,
          inv.index,inv.value,inv.slots,inv.cursor]
    · rw [reg_fallen _ _ _ _ (by decide) (by decide)]
      exact (read_written_other base 18 m18 .x16 .x15 ((cells i).setWidth 64) (by decide) (by decide) (by decide)).trans ptr

end Libp2p.IdxAdd.RISCV64
