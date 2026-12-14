import Proofs.SlotARM64Steps
import Requirements.OnStreamCloseARM64Equal
import Proofs.ShellAddressARM64Steps
import Proofs.OnStreamCloseARM64Frame
import Proofs.OnStreamCloseReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.OnStreamClose.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

structure Ready (base : Word) (s : State) (q : Request) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a n, m.canWrite a n = s.mem.canWrite a n
  outside : ∀ a, ¬Contains (s.readReg64 .x0) q.extent a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

open Libp2p.VarintLength.ARM64 (write8_perm)
theorem Ready.update {base : Word} {s : State} {q : Request} {m n : Memory}
    (r : Ready base s q m) (b : CallBoundary base s q)
    (unchanged : ∀ a, ¬Contains (s.readReg64 .x0) q.extent a → n.cells a = m.cells a)
    (grant : ∀ a k, n.canWrite a k = m.canWrite a k)
    (perm : ∀ a, n.perm a = m.perm a) : Ready base s q n := by
  refine ⟨image_transport r.code ?_, fun a k => (grant a k).trans (r.grants a k),
    fun a h => (unchanged a h).trans (r.outside a h), fun a => (perm a).trans (r.perms a)⟩
  intro j
  exact unchanged _ (fun inside => (b.separate _ inside).1 ⟨j,rfl⟩)

theorem Ready.size {base : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready base s q m) (b : CallBoundary base s q) (inside : inTable q) :
    Ready base s q (m.write64 (record (s.readReg64 .x0) q + 24#64) (pending q)) := by
  apply r.update b
  · intro a outside
    have limit := (slot_bound b.valid inside).2.2
    apply write64_outside
    intro i eq
    apply outside
    refine ⟨⟨slot q + 24 + i.val,by omega⟩,?_⟩
    simpa [record,BitVec.ofNat_add,BitVec.add_assoc] using eq
  · intro a k
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]
  · intro a
    simp only [Memory.write64, write8_perm]

theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]



theorem flags_adv (s : State) (f : PState) : (s.setPState f).advancePC.pstate = f := rfl


theorem cmp32_zero (x y : Word) : (compare32 x y).z = (Slot.low32 x == Slot.low32 y) :=
  Slot.ARM64.compare32_zero x y

theorem carry (x y : Word) : (compareFlags x y).c = !decide (x < y) := by
  rw [compare_carry]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def]

open Libp2p.Slot (low32 high32 low32_nat high32_nat)
theorem low_high (word : Word) : low32 (high32 word) = high32 word := by
  apply BitVec.eq_of_toNat_eq
  rw [low32_nat, Slot.Handle.index, high32_nat, Slot.Handle.generation]
  apply Nat.mod_eq_of_lt
  have h := word.isLt
  omega

theorem record_eq (state : Word) (q : Request) :
    state + BitVec.ofNat 64 (slot q) = record state q := rfl

end Libp2p.OnStreamClose.ARM64
