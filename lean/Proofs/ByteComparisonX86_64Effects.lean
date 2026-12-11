import Proofs.ByteComparisonX86_64Bounds

namespace Libp2p.ByteComparison.X86_64

open X86
open Discv5.Baseline (Region)
open ByteEquality.X86_64 (descriptor resultRegion)

private theorem outsideWord {r : Region} (fit : r.Valid) (width : 8 ≤ r.size) {a : Val}
    (away : ¬r.Contains a) : ∀ i < 8, a ≠ r.base + BitVec.ofNat 64 i := by
  intro i hi hit
  change r.base.toNat + r.size ≤ 2 ^ 64 at fit
  have normalized : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  apply away
  change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size
  rw [hit, normalized]
  omega

theorem output_frame {base : Val} {s : Cpu} (entry : Entry base s)
    (r : Option Bool) (calls : Bool) (a : Val)
    (outsideStack : ¬(frameArea s).Contains a) (outsideOut : ¬(resultRegion s).Contains a) :
    (resultMemory base s r calls).read a = s.mem.read a := by
  have outsideSlot : ∀ i < 8, a ≠ callSlot s + BitVec.ofNat 64 i :=
    outsideWord (r := frameArea s) entry.leaf.stackFit (show 8 ≤ 8 by decide) outsideStack
  have outsideResult : ∀ i < 8, a ≠ s.regs.rcx + BitVec.ofNat 64 i :=
    outsideWord (r := resultRegion s) entry.leaf.resultFit (show 8 ≤ 8 by decide) outsideOut
  have saved : (if calls then savedMemory base s else s.mem).read a = s.mem.read a := by
    cases calls
    · rfl
    · exact VarintLength.X86_64.writeN_outside s.mem (callSlot s) a (sitePC base 21) 8 outsideSlot
  have finish (m : Mem) (preserves : m.read a = s.mem.read a) :
      (resultAt m s.regs.rcx r).read a = s.mem.read a := by
    cases r with
    | none => exact preserves
    | some b =>
      exact (VarintLength.X86_64.writeN_outside m s.regs.rcx a
        (ByteEquality.X86_64.resultValue b) 8 outsideResult).trans preserves
  exact finish _ saved

private theorem side_count (side : GuardSide) (s : Cpu) : (side.sites s).length ≤ 5 := by
  unfold GuardSide.sites
  split
  · exact (show 3 ≤ 5 by decide)
  · exact Nat.le_refl 5

private theorem mismatch_count (s : Cpu) : (mismatchSites s).length ≤ 20 := by
  have left := side_count .left (publicReady s)
  have right := side_count .right (publicReady s)
  unfold mismatchSites guardSites
  by_cases badLeft : bad .left (publicReady s) <;>
    by_cases valid : (job s).Valid <;>
    simp [badLeft, valid] <;>
    omega

theorem trace_count {base : Val} {s : Cpu} (entry : Entry base s) :
    (trace base s).length ≤ 37 + 9 * (descriptor s).count.toNat := by
  by_cases matching : (descriptor s).count = rightLength s
  · obtain ⟨_, _, _, _, bound⟩ :=
      ByteEquality.X86_64.equal.termination (callee base) (leafInput base s) entry.leaf
    rw [rewriteDescriptor entry] at bound
    simp only [trace, if_pos matching, List.length_append, entryLog, exitLog, fixedLog_length,
      List.length_cons, List.length_nil]
    omega
  · have count := mismatch_count s
    simp only [trace, if_neg matching, fixedLog_length]
    omega

end Libp2p.ByteComparison.X86_64
