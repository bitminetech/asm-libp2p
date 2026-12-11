import Proofs.CopyRISCV64Reference
import Proofs.ByteEqualityRISCV64Reference
import Proofs.ByteEqualityRISCV64Schedule

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (DataAccess AccessWithin addr_offset_nat advanceAddress)

theorem entryReads {p base arg left right out target inputs s} (e : Entry p base arg left right out target inputs s) :
    DescriptorReads inputs arg := by
  intro off known
  have small : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 := by simpa using known
  have room : (sign_extend (m := 64) off).toNat ≤ 32 ∧ (sign_extend (m := 64) off).toNat % 8 = 0 := by
    rcases small with rfl | rfl | rfl | rfl | rfl <;> decide
  have descriptorFit := e.jobFits
  let i := (sign_extend (m := 64) off).toNat
  have addr : arg + sign_extend (m := 64) off = arg + BitVec.ofNat 64 i := by simp [i]
  refine ⟨⟨⟨arg, 40⟩, e.jobRegion, ?_⟩, ?_⟩
  · rw [addr]
    intro k hk
    rw [advanceAddress]
    exact Libp2p.VarintLength.RISCV64.region_contains_offset ⟨arg, 40⟩ descriptorFit _ (by change i + k < 40; omega)
  · rw [addr, addr_offset_nat (by omega)]
    have align := e.jobAligned
    change arg.toNat % 8 = 0 at align
    omega

theorem regionSpan {address : Address} {size offset n : Nat}
    (fits : address.toNat + size ≤ 2 ^ 64) (bound : offset + n ≤ size) :
    Span ⟨address, size⟩ (address + BitVec.ofNat 64 offset) n := by
  intro k hk
  rw [advanceAddress]
  exact Libp2p.VarintLength.RISCV64.region_contains_offset ⟨address, size⟩ fits _ (by
    change offset + k < size
    omega)

theorem outputSpan {out : Address} (fits : out.toNat + 8 ≤ 2 ^ 64) :
    Span ⟨out, 8⟩ out 8 := by
  simpa using (regionSpan (offset := 0) (n := 8) fits (by omega))

theorem entryRange {p base job left right out target inputs s}
    (entry : Entry p base job left right out target inputs s)
    (good : (readJob p s job).toJob.Valid) :
    let j := readJob p s job
    PairReadable inputs (left + j.leftOffset) (right + j.rightOffset) 0 j.count.toNat := by
  let j := readJob p s job
  change PairReadable inputs (left + j.leftOffset) (right + j.rightOffset) 0 j.count.toNat
  intro k hk
  have side {a : Address} {offset extent : BitVec 64}
      (fit : a.toNat + extent.toNat ≤ 2 ^ 64) (le : offset.toNat + j.count.toNat ≤ extent.toNat)
      (member : (⟨a, extent.toNat⟩ : Region) ∈ inputs) :
      ∃ r ∈ inputs, Span r (a + offset + BitVec.ofNat 64 (0 + k)) 1 := by
    refine ⟨⟨a, extent.toNat⟩, member, ?_⟩
    have addr : a + offset + BitVec.ofNat 64 (0 + k) = a + BitVec.ofNat 64 (offset.toNat + k) := by
      rw [Nat.zero_add, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]
    rw [addr]
    exact regionSpan fit (by change offset.toNat + k + 1 ≤ extent.toNat; omega)
  exact ⟨side entry.leftFits good.1 entry.leftRegion, side entry.rightFits good.2 entry.rightRegion⟩

theorem codeWithin {base : Address} (valid : (⟨base, executableExtent⟩ : Region).Valid) (i : Index) :
    Span ⟨base, executableExtent⟩ (sitePC base i) 4 :=
  code_span base valid _ 4 (site_bounds (siteMember i)).1

private theorem repeatedLength (body : List Index) (n : Nat) :
    (List.replicate n body).flatten.length = n * body.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]

private theorem descriptorWithin {base job : Address} {inputs : List Region} {output : Region}
    (reads : DescriptorReads inputs job) (i : Index) :
    ∀ a ∈ (setupEvent base job i).2, AccessWithin inputs output a := by
  intro a known
  unfold setupEvent at known
  split at known <;> simp only [List.mem_singleton, List.not_mem_nil] at known
  all_goals first | contradiction | subst a; exact (reads _ (by simp)).1

private theorem payloadWithin {base left right : Address} {inputs : List Region} {output : Region}
    {start n : Nat} (readable : PairReadable inputs left right start n) :
    ∀ a ∈ (repeatEvents base left right start n).flatMap Prod.snd, AccessWithin inputs output a := by
  induction n generalizing start with
  | zero => simp [repeatEvents]
  | succ n ih =>
    intro a known
    simp only [repeatEvents, List.flatMap_append, List.mem_append] at known
    rcases known with here | later
    · have readableNow := readable 0 (by omega)
      simp only [Nat.add_zero] at readableNow
      change a ∈ ([⟨left + BitVec.ofNat 64 start, 1, false⟩,
        ⟨right + BitVec.ofNat 64 start, 1, false⟩] : List DataAccess) at here
      simp only [List.mem_cons, List.not_mem_nil, or_false] at here
      rcases here with rfl | rfl
      · exact readableNow.1
      · exact readableNow.2
    · apply ih _ a later
      intro k hk
      simpa only [Nat.add_assoc, Nat.add_comm 1 k] using readable (k + 1) (by omega)

theorem dataWithin {p base job left right out target inputs s}
    (entry : Entry p base job left right out target inputs s) :
    ∀ a ∈ (callEvents base job left right out (readJob p s job)).flatMap Prod.snd,
      AccessWithin inputs ⟨out, 8⟩ a := by
  let j := readJob p s job
  intro a known
  change a ∈ (callEvents base job left right out j).flatMap Prod.snd at known
  simp only [callEvents, List.flatMap_append, List.mem_append] at known
  rcases known with front | rest
  · obtain ⟨event, eventMem, accessMem⟩ := List.mem_flatMap.mp front
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp eventMem
    exact descriptorWithin (entryReads entry) i a accessMem
  · by_cases good : j.toJob.Valid
    · rw [if_pos good, List.flatMap_append, List.mem_append] at rest
      rcases rest with payload | finish
      · exact payloadWithin (entryRange entry good) a payload
      · change a ∈ ([⟨out, 8, true⟩] : List DataAccess) at finish
        have eq := List.mem_singleton.mp finish
        subst a
        exact outputSpan entry.outputFits
    · rw [if_neg good] at rest
      change a ∈ ([] : List DataAccess) at rest
      exact False.elim (List.not_mem_nil rest)

theorem callLength (j : Descriptor) :
    (callSites j).length ≤ 24 + 9 * j.count.toNat := by
  have setup : (setupSites j).length ≤ 16 := by
    by_cases a : leftOffsetBad j <;> by_cases b : leftCountBad j <;>
      by_cases c : rightOffsetBad j <;> by_cases d : rightCountBad j <;>
        simp_all [setupSites]
  by_cases good : j.toJob.Valid
  · simp only [callSites, if_pos good, List.length_append, repeatedLength]
    change (setupSites j).length + (j.count.toNat * 9 + 8) ≤ _
    omega
  · simp only [callSites, if_neg good, List.length_append]
    change (setupSites j).length + 2 ≤ _
    omega

end Libp2p.ByteEquality.RISCV64
