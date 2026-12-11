import Proofs.CopyX86_64Access

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (observe)

private theorem payloadSiteBound (n : Nat) (i : Site) (h : i ∈ payloadSites n) : i.val < 48 := by
  simp only [payloadSites, List.mem_append, List.mem_flatten] at h
  rcases h with ((⟨l, hl, hi⟩ | head) | ⟨l, hl, hi⟩) | tail
  · have known := (List.eq_of_mem_replicate hl)
    subst l
    simp only [passSites, if_true, wordBody, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
    rcases head with rfl | rfl <;> decide
  · have known := (List.eq_of_mem_replicate hl)
    subst l
    simp only [passSites, Bool.false_eq_true, if_false, byteBody, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hi
    rcases hi with (rfl | rfl) | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl <;> decide

private theorem planKinds (s : Cpu) :
    callPlan s = (1, none) ∨ callPlan s = (2, none) ∨
      ∃ src dst count, callPlan s = (0, some (src, dst, count)) := by
  unfold callPlan wordPlan
  repeat' split
  all_goals first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr ⟨_, _, _, rfl⟩)

def returnAddress (s : Cpu) : Val :=
  s.mem.readSize .q s.regs.rsp

def outcomeMemory (s : Cpu) : Mem :=
  match (callPlan s).2 with
  | none => s.mem
  | some (src, dst, count) => payloadMemory s.mem src dst count.toNat

def outcomeSites (plan : Nat × Option (Word × Word × Word)) : List Site :=
  match plan.2 with
  | none => if plan.1 = 1 then [50, 51] else [52, 53]
  | some (_, _, count) => payloadSites count.toNat ++ [48, 49]

def callSites (s : Cpu) : List Site :=
  validationSites (readJob s) ++ outcomeSites (callPlan s)

def returnAccess (stack : Val) : List Access :=
  [quiet, (some (stack, 8), none)]

def outcomeAccess (stack : Val) (plan : Nat × Option (Word × Word × Word)) : List Access :=
  (match plan.2 with
   | none => []
   | some (src, dst, count) => payloadAccess src dst count) ++ returnAccess stack

def callAccess (s : Cpu) : List Access :=
  (validationSites (readJob s)).map (descriptorAccess s.regs.rdi) ++
    outcomeAccess s.regs.rsp (callPlan s)

theorem exitAccess {i j : Site} {code : Val} (why : Exit i j code) (s : Cpu) (live : s.ms = none) :
    (logEvents [i, j] s).map Observation.access = returnAccess s.regs.rsp := by
  obtain ⟨_, registers, _, _⟩ := exitStatus why s live
  have rsp := congrArg Regs.rsp registers
  cases why
  all_goals
    change [quiet, (some ((step instructions[_]! s).regs.rsp, 8), none)] = _
    rw [rsp]
    rfl

def ABIFrame (s t : Cpu) : Prop :=
  t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧
  t.regs.r15 = s.regs.r15 ∧ t.regs.rdi = s.regs.rdi

private theorem finishInvocation {base : Val} {s a : Cpu} {sites : List Site} {i j : Site} {code : Val}
    (before : Run base sites s a) (kept : Saves s a) (loaded : ImageLoaded base a.mem)
    (running : a.ms = none) (pc : a.rip = sitePC base i) (why : Exit i j code)
    (stack : a.mem.readSize .q s.regs.rsp = returnAddress s)
    (canReturn : canonical (returnAddress s) = true)
    (outside : ∀ k : Site, returnAddress s ≠ sitePC base k) :
    ∃ t, Run base (sites ++ [i, j]) s t ∧
      BeforeReturn base (returnAddress s) (sites ++ [i, j]).length s t ∧
      t.rip = returnAddress s ∧ t.regs.rax = code ∧ ABIFrame s t ∧
      t.ms = none ∧ t.mem = a.mem ∧
      (logEvents (sites ++ [i, j]) s).map Observation.access =
        (logEvents sites s).map Observation.access ++ returnAccess s.regs.rsp := by
  have onStack : a.mem.readSize .q a.regs.rsp = returnAddress s := by rw [kept.1, stack]
  have can : canonical (a.mem.readSize .q a.regs.rsp) = true := by rw [onStack, canReturn]
  obtain ⟨t, exit, atReturn, regs, memory, live⟩ := finish why loaded running pc can
  have run := before.trans exit
  refine ⟨t, run, firstReturn run outside, atReturn.trans onStack, ?_, ?_, live, memory, ?_⟩
  · rw [regs]
  · unfold ABIFrame
    rw [regs]
    exact ⟨congrArg (· + 8) kept.1, kept.2⟩
  · rw [before.logAppend, List.map_append, exitAccess why a running, kept.1]

theorem invoke {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (code : ∀ i : Site, canonical (sitePC base i) = true)
    (canReturn : canonical (returnAddress s) = true)
    (outside : ∀ i : Site, returnAddress s ≠ sitePC base i)
    (rights : ∀ src dst count, (callPlan s).2 = some (src, dst, count) →
      PassesSeparate true base dst (count.toNat / 8) ∧
      PassesSeparate false base (dst + BitVec.ofNat 64 (8 * (count.toNat / 8))) (count.toNat % 8) ∧
      (payloadMemory s.mem src dst count.toNat).readSize .q s.regs.rsp = returnAddress s) :
    ∃ t, Run base (callSites s) s t ∧ BeforeReturn base (returnAddress s) (callSites s).length s t ∧
      t.rip = returnAddress s ∧ t.regs.rax = BitVec.ofNat 64 (callPlan s).1 ∧
      ABIFrame s t ∧ t.ms = none ∧ t.mem = outcomeMemory s ∧
      (logEvents (callSites s) s).map Observation.access = callAccess s := by
  obtain ⟨a, validation, atBody, aMem, aLive, bounded, addresses⟩ := validate image live pc code
  have kept := validation.saves fun i hi => Nat.lt_trans (bounded i hi) (by decide)
  rcases planKinds s with small | invalid | ⟨src, dst, count, valid⟩
  · rw [small] at atBody
    have stack : a.mem.readSize .q s.regs.rsp = returnAddress s := by rw [aMem]; rfl
    obtain ⟨t, run, first, atReturn, status, frame, tLive, memory, access⟩ :=
      finishInvocation validation kept (aMem ▸ image) aLive atBody Exit.tooSmall stack canReturn outside
    refine ⟨t, ?_, ?_, atReturn, ?_, frame, tLive, ?_, ?_⟩
    · simpa [callSites, outcomeSites, small] using run
    · simpa [callSites, outcomeSites, small] using first
    · rw [small]; exact status
    · simpa only [outcomeMemory, small] using memory.trans aMem
    · unfold callSites callAccess
      rw [small]
      change (logEvents (_ ++ [50, 51]) s).map Observation.access = _
      change (logEvents (_ ++ [50, 51]) s).map Observation.access = _ at access
      rw [access, validation.validationAccess bounded]
      rfl
  · rw [invalid] at atBody
    have stack : a.mem.readSize .q s.regs.rsp = returnAddress s := by rw [aMem]; rfl
    obtain ⟨t, run, first, atReturn, status, frame, tLive, memory, access⟩ :=
      finishInvocation validation kept (aMem ▸ image) aLive atBody Exit.invalid stack canReturn outside
    refine ⟨t, ?_, ?_, atReturn, ?_, frame, tLive, ?_, ?_⟩
    · simpa [callSites, outcomeSites, invalid] using run
    · simpa [callSites, outcomeSites, invalid] using first
    · rw [invalid]; exact status
    · simpa only [outcomeMemory, invalid] using memory.trans aMem
    · unfold callSites callAccess
      rw [invalid]
      change (logEvents (_ ++ [52, 53]) s).map Observation.access = _
      change (logEvents (_ ++ [52, 53]) s).map Observation.access = _ at access
      rw [access, validation.validationAccess bounded]
      rfl
  · rw [valid] at atBody
    have planned := congrArg Prod.snd valid
    obtain ⟨source, dest, length⟩ := addresses src dst count planned
    obtain ⟨wide, narrow, stack⟩ := rights src dst count planned
    rw [← dest, ← length] at wide narrow
    obtain ⟨b, payload, atFinish, bLive, bImage, bMem, bodyAccess⟩ :=
      runPayload (aMem ▸ image) aLive atBody (code 32) (code 40) (code 48) wide narrow
    rw [aMem, source, dest, length] at bMem
    have bStack : b.mem.readSize .q s.regs.rsp = returnAddress s := by rw [bMem, stack]
    have bKept := kept.trans (payload.saves fun i hi => Nat.lt_trans (payloadSiteBound _ i hi) (by decide))
    obtain ⟨t, run, first, atReturn, status, frame, tLive, memory, access⟩ :=
      finishInvocation (validation.trans payload) bKept bImage bLive atFinish Exit.success bStack canReturn outside
    refine ⟨t, ?_, ?_, atReturn, ?_, frame, tLive, ?_, ?_⟩
    · simpa [callSites, outcomeSites, valid, length, List.append_assoc] using run
    · simpa [callSites, outcomeSites, valid, length, List.append_assoc] using first
    · rw [valid]; exact status
    · simpa only [outcomeMemory, valid] using memory.trans bMem
    · unfold callSites callAccess
      rw [valid]
      change (logEvents (_ ++ (payloadSites count.toNat ++ [48, 49])) s).map Observation.access = _
      rw [← length, ← List.append_assoc, access, validation.logAppend, List.map_append,
        validation.validationAccess bounded]
      simp only [source, dest] at bodyAccess
      rw [bodyAccess]
      simp only [outcomeAccess, List.append_assoc]

end Libp2p.Copy.X86_64
