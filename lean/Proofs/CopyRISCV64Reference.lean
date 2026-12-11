import Proofs.CopyRISCV64Call

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintPut.RISCV64 (patchByte patchWord)

def memoryView (p : Placement) (t : Machine) : Memory := fun a =>
  if a < 2^64 then UInt8.ofBitVec ((p.view t).byteAt (BitVec.ofNat 64 a)) else 0

def IsolatedWrites (p : Placement) (output : Region) : Prop :=
  ∀ a b, output.Contains a → p.physical a = p.physical b → a = b

theorem memoryView_congr {p : Placement} {s t : Machine} (same : s.mem = t.mem) :
    memoryView p s = memoryView p t := by unfold memoryView Placement.view; rw [same]

theorem memoryView_address {p : Placement} {s : Machine} (a : Address) :
    memoryView p s a.toNat = UInt8.ofBitVec ((p.view s).byteAt a) := by
  simp only [memoryView, if_pos a.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem addr_offset_nat {a : Address} {i : Nat} (fit : a.toNat + i < 2^64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt fit]

theorem addr_ofNat_add (a : Address) (i : Nat) :
    BitVec.ofNat 64 (a.toNat + i) = a + BitVec.ofNat 64 i := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem byteSnapshot {p : Placement} {s : Machine} {src dst : Address} {output : Region}
    (isolated : IsolatedWrites p output) (inside : output.Contains dst) :
    memoryView p (patchByte s (p.physical dst) ((p.view s).byteAt src)) =
      reference (memoryView p s) src.toNat dst.toNat 1 := by
  funext a
  by_cases addr : a = dst.toNat
  · subst a
    rw [memoryView_address, reference, if_pos (by unfold Within; omega)]
    simp only [Nat.sub_self, Nat.add_zero]
    rw [memoryView_address]
    exact congrArg UInt8.ofBitVec (p.view_insert_same s dst _)
  · have outside : ¬Within dst.toNat 1 a := by
      unfold Within
      omega
    rw [reference, if_neg outside]
    by_cases fit : a < 2^64
    · let query := BitVec.ofNat 64 a
      have distinct : p.physical dst ≠ p.physical query := by
        intro eq
        have same := congrArg BitVec.toNat (isolated dst query inside eq)
        exact addr ((Nat.mod_eq_of_lt fit).symm.trans same.symm)
      simp only [memoryView, if_pos fit]
      exact congrArg UInt8.ofBitVec (p.view_insert_other s dst query _ distinct)
    · simp only [memoryView, if_neg fit]

theorem wordSnapshot {p : Placement} {s : Machine} {src dst : Address} {output : Region}
    (isolated : IsolatedWrites p output) (inside : Span output dst 8)
    (sourceFit : src.toNat + 8 ≤ 2^64) (destFit : dst.toNat + 8 ≤ 2^64)
    (contiguous : ∀ i < 8, p.physical (dst + BitVec.ofNat 64 i) = p.physical dst + BitVec.ofNat 64 i) :
    memoryView p (patchWord s (p.physical dst) (extend_value false (mappedBytes (p.view s) src 8))) =
      reference (memoryView p s) src.toNat dst.toNat 8 := by
  funext a
  by_cases hit : Within dst.toNat 8 a
  · let i : Fin 8 := ⟨a - dst.toNat, by unfold Within at hit; omega⟩
    have eq : a = (dst + BitVec.ofNat 64 i.val).toNat := by
      rw [addr_offset_nat (by omega)]
      change a = dst.toNat + (a - dst.toNat)
      unfold Within at hit
      omega
    rw [reference, if_pos hit, eq, memoryView_address]
    have source : src.toNat + ((dst + BitVec.ofNat 64 i.val).toNat - dst.toNat) =
        (src + BitVec.ofNat 64 i.val).toNat := by
      rw [addr_offset_nat (by omega), addr_offset_nat (by omega)]
      omega
    rw [source, memoryView_address]
    exact congrArg UInt8.ofBitVec (virtualWordLane p s src dst i (contiguous _ i.isLt))
  · rw [reference, if_neg hit]
    by_cases fit : a < 2^64
    · let query := BitVec.ofNat 64 a
      have apart (i : Nat) (hi : i < 8) : p.physical dst + BitVec.ofNat 64 i ≠ p.physical query := by
        rw [← contiguous i hi]
        intro same
        have addresses := congrArg BitVec.toNat (isolated _ _ (inside i hi) same)
        rw [addr_offset_nat (by omega)] at addresses
        change dst.toNat + i = a % 2^64 at addresses
        rw [Nat.mod_eq_of_lt fit] at addresses
        exact hit (by unfold Within; omega)
      simp only [memoryView, if_pos fit]
      exact congrArg UInt8.ofBitVec (virtualWordOutside p s src dst query apart)
    · simp only [memoryView, if_neg fit]

theorem advanceAddress (a : Address) (i k : Nat) :
    (a + BitVec.ofNat 64 i) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (i + k) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem copyBytes_reference {p : Placement} {s : Machine} {src dst : Address} {output : Region}
    {index count : Nat}
    (isolated : IsolatedWrites p output)
    (srcFit : src.toNat + index + count ≤ 2^64) (dstFit : dst.toNat + index + count ≤ 2^64)
    (inside : ∀ i < count, output.Contains (dst + BitVec.ofNat 64 (index + i))) :
    memoryView p (copyBytes p count (src + BitVec.ofNat 64 index) (dst + BitVec.ofNat 64 index) s) =
      chunkLoop src.toNat dst.toNat index 1 count (memoryView p s) := by
  induction count generalizing index s with
  | zero => rfl
  | succ n ih =>
    let inAddr := src + BitVec.ofNat 64 index
    let into := dst + BitVec.ofNat 64 index
    let mid := patchByte s (p.physical into) ((p.view s).byteAt inAddr)
    have write : output.Contains into := by simpa using inside 0 (Nat.zero_lt_succ n)
    have snapshot := byteSnapshot (s := s) (src := inAddr) isolated write
    have source : inAddr.toNat = src.toNat + index := addr_offset_nat (by omega)
    have destination : into.toNat = dst.toNat + index := addr_offset_nat (by omega)
    have tail (i : Nat) (bound : i < n) :
        output.Contains (dst + BitVec.ofNat 64 (index + 1 + i)) := by
      rw [show index + 1 + i = index + (i + 1) by omega]
      exact inside (i + 1) (by omega)
    change memoryView p (copyBytes p n (inAddr + BitVec.ofNat 64 1) (into + BitVec.ofNat 64 1) mid) = _
    rw [advanceAddress, advanceAddress, ih (s := mid) (by omega) (by omega) tail]
    rw [show memoryView p mid = _ from snapshot, source, destination]
    rfl

theorem copyWords_reference {p : Placement} {s : Machine} {src dst : Address} {output : Region}
    {index count : Nat}
    (isolated : IsolatedWrites p output)
    (srcFit : src.toNat + index + 8 * count ≤ 2^64) (dstFit : dst.toNat + index + 8 * count ≤ 2^64)
    (inside : ∀ i < count, Span output (dst + BitVec.ofNat 64 (index + 8 * i)) 8)
    (contiguous : ∀ a, Span output a 8 → ∀ i < 8,
      p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i) :
    memoryView p (copyWords p count (src + BitVec.ofNat 64 index) (dst + BitVec.ofNat 64 index) s) =
      chunkLoop src.toNat dst.toNat index 8 count (memoryView p s) := by
  induction count generalizing index s with
  | zero => rfl
  | succ n ih =>
    let inAddr := src + BitVec.ofNat 64 index
    let into := dst + BitVec.ofNat 64 index
    let mid := patchWord s (p.physical into) (extend_value false (mappedBytes (p.view s) inAddr 8))
    have write : Span output into 8 := by simpa using inside 0 (Nat.zero_lt_succ n)
    have source : inAddr.toNat = src.toNat + index := addr_offset_nat (by omega)
    have destination : into.toNat = dst.toNat + index := addr_offset_nat (by omega)
    have snapshot := wordSnapshot (s := s) (src := inAddr) isolated write
      (source ▸ (show src.toNat + index + 8 ≤ 2^64 by omega))
      (destination ▸ (show dst.toNat + index + 8 ≤ 2^64 by omega)) (contiguous into write)
    have tail (i : Nat) (bound : i < n) :
        Span output (dst + BitVec.ofNat 64 (index + 8 + 8 * i)) 8 := by
      rw [show index + 8 + 8 * i = index + 8 * (i + 1) by omega]
      exact inside (i + 1) (by omega)
    change memoryView p (copyWords p n (inAddr + BitVec.ofNat 64 8) (into + BitVec.ofNat 64 8) mid) = _
    rw [advanceAddress, advanceAddress, ih (s := mid) (by omega) (by omega) tail]
    rw [show memoryView p mid = _ from snapshot, source, destination]
    rfl

theorem payloadSnapshot {p : Placement} {s : Machine} {src dst count : Word} {output : Region}
    (isolated : IsolatedWrites p output) (writable : Span output dst count.toNat)
    (sourceFit : src.toNat + count.toNat ≤ 2^64) (destFit : dst.toNat + count.toNat ≤ 2^64)
    (safe : ForwardSafe src.toNat dst.toNat count.toNat)
    (contiguous : ∀ a, Span output a 8 → ∀ i < 8,
      p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i) :
    memoryView p (payloadMachine p src dst count s) =
      reference (memoryView p s) src.toNat dst.toNat count.toNat := by
  let words := wideCount (wide src dst) count.toNat
  let rest := count.toNat - 8 * words
  have fit : 8 * words ≤ count.toNat := by
    dsimp [words, wideCount]
    split
    · omega
    · simp
  have wordSpans (i : Nat) (hi : i < words) : Span output (dst + BitVec.ofNat 64 (0 + 8 * i)) 8 :=
    span_slice writable (by omega)
  have wordsUpdate : memoryView p (copyWords p words src dst s) =
      chunkLoop src.toNat dst.toNat 0 8 words (memoryView p s) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
      using copyWords_reference (s := s) isolated (by omega) (by omega) wordSpans contiguous
  have tailSpans (i : Nat) (hi : i < rest) : output.Contains (dst + BitVec.ofNat 64 (8 * words + i)) :=
    span_member writable (by omega)
  have tailUpdate := copyBytes_reference (s := copyWords p words src dst s) (src := src)
    isolated (by omega) (by omega) tailSpans
  change memoryView p (copyBytes p rest (src + BitVec.ofNat 64 (8 * words))
    (dst + BitVec.ofNat 64 (8 * words)) (copyWords p words src dst s)) = _
  rw [tailUpdate, wordsUpdate]
  exact payloadCopy_exact (wide src dst) (memoryView p s) _ _ _ safe

theorem resolvedSpans {job : WordJob} {src dst source destination count : Word} {inputs : List Region}
    (layout : Layout job.toJob src.toNat dst.toNat)
    (sourceInput : (⟨src, job.sourceExtent.toNat⟩ : Region) ∈ inputs)
    (stateInput : (⟨dst, job.stateExtent.toNat⟩ : Region) ∈ inputs)
    (accepted : (wordPlan job src dst).2 = some (source, destination, count)) :
    (∃ r ∈ inputs, Span r source count.toNat) ∧ Span ⟨dst, job.stateExtent.toNat⟩ destination count.toNat := by
  obtain ⟨range, resolved, sr, dr, cr⟩ := plan_ranges layout accepted
  obtain ⟨_, endpoints⟩ := resolved_bounds _ _ _ _ layout resolved
  have fit := resolved_fit layout resolved
  constructor
  · by_cases ext : job.mode.toNat = 0
    · refine ⟨_, sourceInput, ?_⟩
      intro i hi
      have within := endpoints.2 i (by omega)
      change (if job.mode.toNat = 0 then _ else _) at within
      rw [if_pos ext] at within
      unfold Region.Contains
      rw [addr_offset_nat (by omega), ← sr]
      exact within
    · refine ⟨_, stateInput, ?_⟩
      intro i hi
      have within := endpoints.2 i (by omega)
      change (if job.mode.toNat = 0 then _ else _) at within
      rw [if_neg ext] at within
      unfold Region.Contains
      rw [addr_offset_nat (by omega), ← sr]
      exact within
  · intro i hi
    have within := endpoints.1 i (by omega)
    unfold Region.Contains
    rw [addr_offset_nat (by omega), ← dr]
    exact within

theorem callSnapshot {p : Placement} {s : Machine} {job : WordJob} {src dst : Word}
    (layout : Layout job.toJob src.toNat dst.toNat)
    (isolated : IsolatedWrites p ⟨dst, job.stateExtent.toNat⟩)
    (contiguous : ∀ a, Span ⟨dst, job.stateExtent.toNat⟩ a 8 → ∀ i < 8,
      p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i) :
    ((wordPlan job src dst).1, memoryView p (callMachine p job src dst s)) =
      runJob (memoryView p s) job.toJob src.toNat dst.toNat := by
  rw [← plan_runJob (memoryView p s) layout]
  cases accepted : (wordPlan job src dst).2
  · simp only [callMachine, callMachinePlan, accepted]
  · rename_i tuple
    obtain ⟨source, destination, count⟩ := tuple
    have rights := resolvedSpans (inputs := [⟨src, job.sourceExtent.toNat⟩, ⟨dst, job.stateExtent.toNat⟩])
      layout (by simp) (by simp) accepted
    obtain ⟨range, ok, sr, dt, ct⟩ := plan_ranges layout accepted
    have fits := resolved_fit layout ok
    have ordered := (resolved_bounds _ _ _ _ layout ok).1
    rw [sr, dt, ct] at fits ordered
    simp only [callMachine, callMachinePlan, accepted, Prod.mk.injEq, true_and]
    exact payloadSnapshot isolated rights.2 (by omega) (by omega) ordered contiguous

theorem descriptorSpans {arg : Address} {inputs : List Region}
    (descriptor : (⟨arg, 48⟩ : Region) ∈ inputs) (valid : arg.toNat + 48 ≤ 2^64)
    (aligned : arg.toNat % 8 = 0) : DescriptorReads inputs arg := by
  intro i member
  have fit : i.toNat + 8 ≤ 48 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have widened : sign_extend (m := 64) i = BitVec.ofNat 64 i.toNat := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have multiple : i.toNat % 8 = 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have descriptorWhole : Span ⟨arg, 48⟩ arg 48 := by
    intro j hj
    unfold Region.Contains
    dsimp only
    rw [addr_offset_nat (by omega)]
    omega
  refine ⟨⟨_, descriptor, ?_⟩, ?_⟩
  · rw [widened]
    exact span_slice descriptorWhole fit
  · rw [widened, addr_offset_nat (by omega), Nat.add_mod, aligned, multiple]

theorem wordPlan_statusBound (job : WordJob) (src dst : Word) :
    (wordPlan job src dst).1 < 2^64 := by
  cases result : (wordPlan job src dst).2
  · rcases planShape job src dst result with h | h <;> rw [h] <;> decide
  · rename_i tuple
    obtain ⟨inAddr, outAddr, count⟩ := tuple
    rw [planSuccess job src dst inAddr outAddr count result]
    decide

theorem invoke_reference {p : Placement} {base arg src dst target : Address} {s : Machine}
    {inputs : List Region}
    (boundary : Boundary p s base inputs ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩)
    (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0))
    (argument : GPR.descriptor.get s = some arg)
    (source : GPR.source.get s = some src) (destination : GPR.dest.get s = some dst)
    (context : Layout (readCopyJob p s arg).toJob src.toNat dst.toNat)
    (descriptor : (⟨arg, 48⟩ : Region) ∈ inputs) (descriptorValid : arg.toNat + 48 ≤ 2^64)
    (descriptorAligned : arg.toNat % 8 = 0)
    (sourceInput : (⟨src, (readCopyJob p s arg).sourceExtent.toNat⟩ : Region) ∈ inputs)
    (stateInput : (⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ : Region) ∈ inputs)
    (isolated : IsolatedWrites p ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩)
    (link : s.regs.get? .x1 = some target) (even : Sail.BitVec.access target 0 = 0#1)
    (outside : ∀ i : Index, sitePC base i ≠ target) :
    ∃ t, FirstReturn base target (callTrace (readCopyJob p s arg) src dst) s t ∧
      LocalAccess p base inputs ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ (callTrace (readCopyJob p s arg) src dst) (callAccess (readCopyJob p s arg) arg src dst) s t ∧
      Frame p ⟨dst, (readCopyJob p s arg).stateExtent.toNat⟩ s t ∧
      (GPR.descriptor.get t |>.map BitVec.toNat) =
        some (runJob (memoryView p s) (readCopyJob p s arg).toJob src.toNat dst.toNat).1 ∧
      memoryView p t = (runJob (memoryView p s) (readCopyJob p s arg).toJob src.toNat dst.toNat).2 := by
  have reads := descriptorSpans descriptor descriptorValid descriptorAligned
  obtain ⟨t, run, observed, frame, same, status⟩ := invoke boundary code pc reads argument source destination link even outside
    (fun _ _ _ ok => resolvedSpans context sourceInput stateInput ok)
  have ref := callSnapshot (s := s) context isolated boundary.contiguousOutput
  refine ⟨t, run, observed, frame, ?_, (memoryView_congr same).trans (congrArg Prod.snd ref)⟩
  rw [status, Option.map_some, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordPlan_statusBound ..),
    congrArg Prod.fst ref]

end Libp2p.Copy.RISCV64
