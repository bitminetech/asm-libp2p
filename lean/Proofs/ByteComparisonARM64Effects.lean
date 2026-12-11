import Proofs.ByteComparisonARM64ABI
import Proofs.ByteEqualityARM64Equal

namespace Libp2p.ByteComparison.ARM64

open Arm64
open Discv5.Baseline (Region)
open ByteEquality.ARM64 (Address)
open VarintLength.ARM64 (write64_outside write8_perm)

def ABI (s t : State) : Prop :=
  t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.sp = s.sp ∧
  t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧ Stable s t

theorem invocation_abi {base : Address} {s : State} (entry : Entry base s) :
    ∃ t, Run base (invocationEvents base s) s t ∧
      StepsUntil (program base) (fun v => v.pc = s.readReg64 .lr) s t ∧ ABI s t ∧
      t.mem = outputMemory s (outcome s) ∧ t.readReg64 .x0 = statusWord (outcome s) := by
  obtain ⟨t, run, first, ret, live, sp, fp, lr, memory, status⟩ := invocation entry
  exact ⟨t, run, first, ⟨ret, live, sp, fp, lr, run.stable⟩, memory, status⟩

private theorem outside_write {r : Region} (fit : r.Valid) {a : Address}
    (away : ¬r.Contains a) {off : Nat} (bound : off + 8 ≤ r.size) :
    ∀ i : Fin 8, a ≠ r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val := by
  intro i hit
  change r.base.toNat + r.size ≤ 2 ^ 64 at fit
  have below := i.isLt
  have offLt : off < 2 ^ 64 := by omega
  have atOff : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offLt, Nat.mod_eq_of_lt (by omega)]
  have total : (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val).toNat =
      r.base.toNat + off + i.val := by
    rw [BitVec.toNat_add, atOff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  apply away
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size
  rw [hit, total]
  omega

theorem output_frame {base : Address} {s : State} (entry : Entry base s)
    (r : Option Bool) (a : Address)
    (awayFrame : ¬(frameArea s).Contains a) (awayOut : ¬(ByteEquality.ARM64.resultRegion s).Contains a) :
    (outputMemory s r).read8 a = s.mem.read8 a := by
  have fitFrame : (frameArea s).Valid := by
    change (frameBase s).toNat + 16 ≤ 2 ^ 64
    rw [frameBase, BitVec.toNat_add]
    change (s.sp.toNat + 18446744073709551600) % 18446744073709551616 + 16 ≤ 18446744073709551616
    have nonwrap := entry.frameNonwrap
    have bounds := s.sp.isLt
    omega
  have high : ∀ i : Fin 8, a ≠ frameBase s + 8#64 + BitVec.ofNat 64 i.val :=
    outside_write fitFrame awayFrame (off := 8) (show 8 + 8 ≤ 16 by decide)
  have low : ∀ i : Fin 8, a ≠ frameBase s + BitVec.ofNat 64 i.val := by
    simpa only [frameArea, BitVec.add_zero] using
      outside_write fitFrame awayFrame (off := 0) (show 0 + 8 ≤ 16 by decide)
  have keep : (frameMemory s).read8 a = s.mem.read8 a := by
    unfold frameMemory Memory.read8
    rw [write64_outside _ _ _ _ high, write64_outside _ _ _ _ low]
  cases r with
  | none => exact keep
  | some b =>
    have out : ∀ i : Fin 8, a ≠ s.readReg64 .x3 + BitVec.ofNat 64 i.val := by
      simpa only [ByteEquality.ARM64.resultRegion, BitVec.add_zero] using
        outside_write entry.leaf.outputFit awayOut (off := 0) (show 0 + 8 ≤ 8 by decide)
    have eq := write64_outside (frameMemory s) (s.readReg64 .x3) a (ByteEquality.ARM64.resultValue b) out
    unfold outputMemory Memory.read8 at *
    rw [eq]
    exact keep

theorem output_permissions (s : State) (r : Option Bool) (a : Address) :
    (outputMemory s r).perm a = s.mem.perm a := by
  cases r <;> simp only [outputMemory, frameMemory, Memory.write64, write8_perm]

private theorem side_count (base : Address) (s : State) (side : BoundsSide) :
    (side.events base s).length ≤ 5 := by
  unfold BoundsSide.events
  split
  · exact (show 3 ≤ 5 from by decide)
  · exact Nat.le_refl 5

private theorem mismatch_count (base : Address) (s : State) (flag : Bool) :
    (mismatchEvents base s flag).length ≤ 3 := by
  cases flag
  · exact (show 2 ≤ 3 from by decide)
  · exact Nat.le_refl 3

theorem trace_count {base : Address} {s : State} (entry : Entry base s) :
    (invocationEvents base s).length ≤ 36 + 7 * (ByteEquality.ARM64.descriptor s).count.toNat := by
  unfold invocationEvents
  split
  · obtain ⟨_, _, _, _, leafCount⟩ := ByteEquality.ARM64.equal.termination (callee base) (atLeaf base s) (leaf_entry entry)
    rw [atLeaf_descriptor entry] at leafCount
    simp only [List.length_append, frameEvents, lengthEvents, returnEvents, List.length_cons, List.length_nil]
    omega
  · have bounds : (boundsEvents base (ready base s)).length ≤ 10 := by
      unfold boundsEvents
      rw [List.length_append]
      split
      · have := side_count base (ready base s) BoundsSide.left
        simp only [List.length_nil]
        omega
      · have := side_count base (ready base s) BoundsSide.left
        have := side_count base (ready base s) BoundsSide.right
        omega
    have tail := mismatch_count base s (outcome s).isSome
    simp only [List.length_append, frameEvents, lengthEvents, returnEvents, List.length_cons, List.length_nil]
    omega

end Libp2p.ByteComparison.ARM64
