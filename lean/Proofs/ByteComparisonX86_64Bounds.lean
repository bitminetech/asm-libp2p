import Proofs.ByteComparisonX86_64Public

namespace Libp2p.ByteComparison.X86_64

open X86
open Discv5.Baseline (Region)
open VarintPut.X86_64 (Observation)
open ByteEquality.X86_64 (Access Fits access descriptor resultRegion)

def frameArea (s : Cpu) : Region := ⟨callSlot s, 8⟩
def returnArea (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def jobArea (s : Cpu) : Region := ⟨s.regs.rdi, 48⟩

def InBounds (s : Cpu) (a : Access) : Prop :=
  Fits (frameArea s) a ∨
    if a.1 then Fits (resultRegion s) a else
      Fits (jobArea s) a ∨ Fits (ByteEquality.X86_64.leftRegion s) a ∨
      Fits (ByteEquality.X86_64.rightRegion s) a ∨ Fits (returnArea s) a

private theorem fitsWord {r : Region} {off : Nat} {write : Bool}
    (valid : r.Valid) (bound : off + 8 ≤ r.size) :
    Fits r (write, r.base + BitVec.ofNat 64 off, 8) := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  have room : r.base.toNat + off < 2^64 := by omega
  have exactAddr : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64), Nat.mod_eq_of_lt room]
  intro i hi
  change i < 8 at hi
  change _ + i < 2^64 ∧ r.base.toNat ≤ _ + i ∧ _ + i < r.base.toNat + r.size
  rw [exactAddr]
  omega

private def wrapperAccesses (s : Cpu) : List Access :=
  [ (false, s.regs.rdi, 8), (false, s.regs.rdi + 8#64, 8), (false, s.regs.rdi + 16#64, 8),
    (false, s.regs.rdi + 24#64, 8), (false, s.regs.rdi + 32#64, 8), (false, s.regs.rdi + 40#64, 8),
    (true, s.regs.rcx, 8), (true, callSlot s, 8), (false, s.regs.rsp, 8) ]

private theorem wrapperFits {base : Val} {s : Cpu} (entry : Entry base s)
    {a : Access} (known : a ∈ wrapperAccesses s) : InBounds s a := by
  simp only [wrapperAccesses, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply Or.inr ∘ Or.inl
    simpa only [jobArea, BitVec.add_zero] using
      fitsWord (r := jobArea s) (off := 0) (write := false) entry.descriptorFit (show 0 + 8 ≤ 48 by decide)
  · exact Or.inr (Or.inl (fitsWord entry.descriptorFit (show 8 + 8 ≤ 48 by decide)))
  · exact Or.inr (Or.inl (fitsWord entry.descriptorFit (show 16 + 8 ≤ 48 by decide)))
  · exact Or.inr (Or.inl (fitsWord entry.descriptorFit (show 24 + 8 ≤ 48 by decide)))
  · exact Or.inr (Or.inl (fitsWord entry.descriptorFit (show 32 + 8 ≤ 48 by decide)))
  · exact Or.inr (Or.inl (fitsWord entry.descriptorFit (show 40 + 8 ≤ 48 by decide)))
  · apply Or.inr
    simpa only [resultRegion, BitVec.add_zero] using
      fitsWord (r := resultRegion s) (off := 0) (write := true) entry.leaf.resultFit (show 0 + 8 ≤ 8 by decide)
  · apply Or.inl
    simpa only [frameArea, BitVec.add_zero] using
      fitsWord (r := frameArea s) (off := 0) (write := true) entry.leaf.stackFit (show 0 + 8 ≤ 8 by decide)
  · apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
    simpa only [returnArea, BitVec.add_zero] using
      fitsWord (r := returnArea s) (off := 0) (write := false) entry.returnFit (show 0 + 8 ≤ 8 by decide)

private theorem stack_slot (sp : Val) : sp - 8#64 - 8#64 = sp - 16#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem entryData (base : Val) (s : Cpu) :
    ∀ a ∈ (entryLog base s).flatMap access, a ∈ wrapperAccesses s := by
  intro a found
  have shape : (entryLog base s).flatMap access =
      [(false, s.regs.rdi + 32#64, 8), (false, s.regs.rdi + 40#64, 8), (true, callSlot s, 8)] := by
    simp [entryLog, fixedLog, fixedObserve, access, stackAfter, callSlot, stack_slot]
  rw [shape] at found
  simp only [List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl <;> simp [wrapperAccesses]

private theorem exitData (base : Val) (s : Cpu) :
    ∀ a ∈ (exitLog base s).flatMap access, a ∈ wrapperAccesses s := by
  intro a found
  have shape : (exitLog base s).flatMap access = [(false, s.regs.rsp, 8)] := by
    simp [exitLog, fixedLog, fixedObserve, access, stackAfter, BitVec.sub_add_cancel]
  rw [shape, List.mem_singleton] at found
  rw [found]
  simp [wrapperAccesses]

private theorem mismatchData (base : Val) (s : Cpu) :
    ∀ a ∈ (fixedLog base s.regs.rdi s.regs.rcx (mismatchSites s) s.regs.rsp).flatMap access,
      a ∈ wrapperAccesses s := by
  intro a found
  by_cases off : GuardSide.left.failedOffset (publicReady s) <;>
    by_cases stop : bad .left (publicReady s) <;>
    by_cases other : GuardSide.right.failedOffset (publicReady s) <;>
    by_cases valid : (job s).Valid <;>
    simp [mismatchSites, guardSites, GuardSide.sites, off, stop, other, valid,
      GuardSide.readSite, GuardSide.subSite, GuardSide.carrySite, GuardSide.cmpSite, GuardSide.lenSite,
      fixedLog, fixedObserve, access, stackAfter, BitVec.sub_add_cancel, wrapperAccesses] at found ⊢ <;>
    grind only

private theorem leafFits {base : Val} {s : Cpu} (entry : Entry base s) {a : Access}
    (bounds : ByteEquality.X86_64.InBounds (leafInput base s) a) : InBounds s a := by
  unfold ByteEquality.X86_64.InBounds at bounds
  by_cases write : a.1 = true
  · rw [if_pos write] at bounds
    exact Or.inr (by rw [if_pos write]; exact bounds)
  · rw [if_neg write] at bounds
    rcases bounds with j | l | r | sp
    · apply Or.inr
      rw [if_neg write]
      apply Or.inl
      intro i hi
      have ⟨inWord, low, high⟩ := j i hi
      change a.2.1.toNat + i < s.regs.rdi.toNat + 40 at high
      exact ⟨inWord, low, by change a.2.1.toNat + i < s.regs.rdi.toNat + 48; omega⟩
    · apply Or.inr
      rw [if_neg write]
      apply Or.inr ∘ Or.inl
      simpa only [ByteEquality.X86_64.leftRegion, rewriteDescriptor entry] using l
    · apply Or.inr
      rw [if_neg write]
      apply Or.inr ∘ Or.inr ∘ Or.inl
      simpa only [ByteEquality.X86_64.rightRegion, rewriteDescriptor entry] using r
    · exact Or.inl sp

theorem trace_bounds {base : Val} {s : Cpu} (entry : Entry base s)
    {e : Observation} {a : Access} (found : e ∈ trace base s) (seen : a ∈ access e) : InBounds s a := by
  by_cases matching : (descriptor s).count = rightLength s
  · simp only [trace, if_pos matching, List.mem_append] at found
    rcases found with (front | body) | back
    · exact wrapperFits entry (entryData base s a (List.mem_flatMap.mpr ⟨e, front, seen⟩))
    · obtain ⟨_, _, bounded, _⟩ := ByteEquality.X86_64.equal.memorySafety (callee base) (leafInput base s) entry.leaf
      exact leafFits entry (bounded e body a seen)
    · exact wrapperFits entry (exitData base s a (List.mem_flatMap.mpr ⟨e, back, seen⟩))
  · rw [trace, if_neg matching] at found
    exact wrapperFits entry (mismatchData base s a (List.mem_flatMap.mpr ⟨e, found, seen⟩))

end Libp2p.ByteComparison.X86_64
