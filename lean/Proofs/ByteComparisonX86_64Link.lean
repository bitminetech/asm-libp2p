import Proofs.ByteComparisonX86_64Exit

namespace Libp2p.ByteComparison.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open ByteEquality.X86_64 (descriptor)

def callSlot (s : Cpu) : Val := s.regs.rsp - 16#64

def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def savedMemory (base : Val) (s : Cpu) : Mem :=
  s.mem.writeSize .q (callSlot s) (sitePC base 21)

def leafInput (base : Val) (s : Cpu) : Cpu :=
  { s with regs := {s.regs with rsp := callSlot s}, rip := callee base, mem := savedMemory base s }

structure Entry (base : Val) (s : Cpu) : Prop where
  pc : s.rip = sitePC base 0
  live : s.ms = none
  image : ImageLoaded base s.mem
  canonicalPC : ∀ i, canonical (sitePC base i) = true
  canonicalCallee : canonical (callee base) = true
  canonicalReturn : canonical (returnAddress s) = true
  outside : ∀ i, returnAddress s ≠ sitePC base i
  outsideCallee : ∀ i, returnAddress s ≠ ByteEquality.X86_64.sitePC (callee base) i
  leaf : ByteEquality.X86_64.Entry (callee base) (leafInput base s)
  descriptorFit : Discv5.Baseline.Region.Valid ⟨s.regs.rdi, 48⟩
  returnFit : Discv5.Baseline.Region.Valid ⟨s.regs.rsp, 8⟩
  slotApartImage : Disjoint base 70 (callSlot s) 8
  slotApartJob : Disjoint s.regs.rdi 48 (callSlot s) 8
  slotApartLeft : Disjoint s.regs.rsi (ByteEquality.X86_64.leftRegion s).size (callSlot s) 8
  slotApartRight : Disjoint s.regs.rdx (ByteEquality.X86_64.rightRegion s).size (callSlot s) 8
  slotApartReturn : Disjoint s.regs.rsp 8 (callSlot s) 8
  outApartImage : Disjoint base 70 s.regs.rcx 8
  outApartReturn : Disjoint s.regs.rsp 8 s.regs.rcx 8

theorem leaf_return (base : Val) (s : Cpu) :
    ByteEquality.X86_64.returnAddress (leafInput base s) = sitePC base 21 := by
  change (s.mem.writeSize .q (callSlot s) (sitePC base 21)).readSize .q (callSlot s) = sitePC base 21
  exact readSize_writeSize_q _ _ _

private theorem rewriteDescriptor {base : Val} {s : Cpu} (entry : Entry base s) :
    descriptor (leafInput base s) = descriptor s := by
  have keep : Agree (savedMemory base s) s.mem s.regs.rdi 48 :=
    (show Agree s.mem s.mem s.regs.rdi 48 from fun _ _ => rfl).writeWord entry.slotApartJob
  have part (i : Nat) (fit : i + 8 ≤ 48) :
      (savedMemory base s).readSize .q (s.regs.rdi + BitVec.ofNat 64 i) =
        s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 i) := by
    apply Agree.readWord
    intro a mem
    exact keep a (subspan fit mem)
  have at0 := part 0 (by decide)
  rw [BitVec.add_zero] at at0
  change ByteEquality.X86_64.Descriptor.mk ((savedMemory base s).readSize .q s.regs.rdi)
    ((savedMemory base s).readSize .q (s.regs.rdi + 8#64))
    ((savedMemory base s).readSize .q (s.regs.rdi + 16#64))
    ((savedMemory base s).readSize .q (s.regs.rdi + 24#64))
    ((savedMemory base s).readSize .q (s.regs.rdi + 32#64)) = _
  rw [at0, part 8 (by decide), part 16 (by decide), part 24 (by decide), part 32 (by decide)]
  rfl

private theorem snapshot_eq {m n : Mem} {r : Discv5.Baseline.Region} (agree : Agree m n r.base r.size) :
    ByteEquality.X86_64.snapshot m r = ByteEquality.X86_64.snapshot n r := by
  unfold ByteEquality.X86_64.snapshot
  congr 1
  apply Array.ext
  · simp
  · intro i hm hn
    rw [Array.getElem_ofFn, Array.getElem_ofFn]
    have fit : i < r.size := by simpa using hm
    change UInt8.ofBitVec (m.read (r.base + BitVec.ofNat 64 i)) = _
    rw [agree _ ⟨i, fit, rfl⟩]
    rfl

def outcome (s : Cpu) : Option Bool :=
  evaluate (job s) (ByteEquality.X86_64.snapshot s.mem (ByteEquality.X86_64.leftRegion s))
    (ByteEquality.X86_64.snapshot s.mem (ByteEquality.X86_64.rightRegion s))
    (ByteEquality.X86_64.snapshot_size _ _) (ByteEquality.X86_64.snapshot_size _ _)

def resultAt (m : Mem) (out : Val) (result : Option Bool) : Mem :=
  match result with
  | none => m
  | some b => m.writeSize .q out (ByteEquality.X86_64.resultValue b)

def resultMemory (base : Val) (s : Cpu) (result : Option Bool) (calls : Bool) : Mem :=
  resultAt (if calls then savedMemory base s else s.mem) s.regs.rcx result

def statusWord (r : Option Bool) : Val := if r.isSome then 0 else 1

private theorem eval_congr (j : ByteEquality.Job) (l₁ l₂ r₁ r₂ : ByteArray)
    (eqL : l₁ = l₂) (eqR : r₁ = r₂) (sL₁ : l₁.size = j.leftExtent) (sL₂ : l₂.size = j.leftExtent)
    (sR₁ : r₁.size = j.rightExtent) (sR₂ : r₂.size = j.rightExtent) :
    ByteEquality.evaluate j l₁ r₁ sL₁ sR₁ = ByteEquality.evaluate j l₂ r₂ sL₂ sR₂ := by
  cases eqL
  cases eqR
  rfl

private def evalMem (d : ByteEquality.X86_64.Descriptor) (m : Mem) (l r : Val) : Option Bool :=
  ByteEquality.evaluate d.toJob (ByteEquality.X86_64.snapshot m ⟨l, d.leftExtent.toNat⟩)
    (ByteEquality.X86_64.snapshot m ⟨r, d.rightExtent.toNat⟩)
    (ByteEquality.X86_64.snapshot_size _ _) (ByteEquality.X86_64.snapshot_size _ _)

theorem leaf_outcome {base : Val} {s : Cpu} (entry : Entry base s)
    (matching : (descriptor s).count = rightLength s) :
    ByteEquality.X86_64.outcome (leafInput base s) = outcome s := by
  have ref : outcome s = ByteEquality.X86_64.outcome s :=
    evaluate_equal_lengths _ _ _ _ _ (congrArg BitVec.toNat matching)
  rw [ref]
  change evalMem (descriptor (leafInput base s)) (savedMemory base s) s.regs.rsi s.regs.rdx =
    evalMem (descriptor s) s.mem s.regs.rsi s.regs.rdx
  rw [rewriteDescriptor entry]
  have left : Agree (savedMemory base s) s.mem s.regs.rsi (ByteEquality.X86_64.leftRegion s).size :=
    (show Agree s.mem s.mem _ _ from fun _ _ => rfl).writeWord entry.slotApartLeft
  have right : Agree (savedMemory base s) s.mem s.regs.rdx (ByteEquality.X86_64.rightRegion s).size :=
    (show Agree s.mem s.mem _ _ from fun _ _ => rfl).writeWord entry.slotApartRight
  exact eval_congr _ _ _ _ _ (snapshot_eq left) (snapshot_eq right) _ _ _ _

private theorem write_keeps_image {base p : Val} {m : Mem} (word : Val) (image : ImageLoaded base m)
    (apart : Disjoint base 70 p 8) : ImageLoaded base (m.writeSize .q p word) := by
  have agree := (show Agree m m base 70 from fun _ _ => rfl).writeWord (word := word) apart
  unfold ImageLoaded memoryImage at *
  refine Eq.trans ?_ image
  apply List.map_congr_left
  intro i hi
  rw [agree _ ⟨i, List.mem_range.mp hi, rfl⟩]

theorem result_keeps_image {base : Val} {s : Cpu} (entry : Entry base s) (r : Option Bool)
    (calls : Bool) : ImageLoaded base (resultMemory base s r calls) := by
  have saved : ImageLoaded base (if calls then savedMemory base s else s.mem) := by
    cases calls
    · exact entry.image
    · change ImageLoaded base (savedMemory base s)
      exact write_keeps_image (sitePC base 21) entry.image entry.slotApartImage
  have retain (m : Mem) (resident : ImageLoaded base m) : ImageLoaded base (resultAt m s.regs.rcx r) := by
    cases r with
    | none => exact resident
    | some b => exact write_keeps_image (ByteEquality.X86_64.resultValue b) resident entry.outApartImage
  exact retain (if calls then savedMemory base s else s.mem) saved

theorem result_keeps_return {base : Val} {s : Cpu} (entry : Entry base s) (r : Option Bool)
    (calls : Bool) : (resultMemory base s r calls).readSize .q s.regs.rsp = returnAddress s := by
  have saved : (if calls then savedMemory base s else s.mem).readSize .q s.regs.rsp = returnAddress s := by
    cases calls
    · rfl
    · change (savedMemory base s).readSize .q s.regs.rsp = returnAddress s
      exact readWord_disjoint s.mem s.regs.rsp (callSlot s) (sitePC base 21) entry.slotApartReturn
  have retain (m : Mem) (old : m.readSize .q s.regs.rsp = returnAddress s) :
      (resultAt m s.regs.rcx r).readSize .q s.regs.rsp = returnAddress s := by
    cases r with
    | none => exact old
    | some b => exact (readWord_disjoint m s.regs.rsp s.regs.rcx
        (ByteEquality.X86_64.resultValue b) entry.outApartReturn).trans old
  exact retain (if calls then savedMemory base s else s.mem) saved

end Libp2p.ByteComparison.X86_64
