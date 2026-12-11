import Proofs.CopyX86_64Room

namespace Libp2p.Copy.X86_64

open X86

def readJob (s : Cpu) : WordJob :=
  let word (offset : Val) := s.mem.readSize .q (s.regs.rdi + offset)
  ⟨word 0, word 8, word 16, word 24, word 32, word 40⟩

def destinationSites (j : WordJob) : List Site :=
  [0, 1, 2] ++ if comparison .b j.stateExtent j.destinationOffset then [3, 4] else [3, 4, 5, 6, 7]

theorem validateDestination {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (jump : canonical (sitePC base 50) = true) :
    let j := readJob s
    let room := machineRoom j.destinationOffset j.count j.stateExtent
    ∃ t, Run base (destinationSites j) s t ∧ t.rip = sitePC base (if room then 8 else 50) ∧
      t.mem = s.mem ∧ t.ms = none ∧
      t.regs = ((s.regs.set .r10 j.count).set .r11 j.destinationOffset).set .rax
        (if comparison .b j.stateExtent j.destinationOffset then j.stateExtent
          else j.stateExtent - j.destinationOffset) := by
  dsimp only
  obtain ⟨a, load, atCheck, aLive, aMem, aRegs⟩ := readDestination image live pc
  obtain ⟨t, check, endPC, tLive, tMem, tRegs⟩ :=
    checkRoom .destination (aMem ▸ image) aLive atCheck jump
  rw [aRegs] at check endPC tRegs
  change Run base (if comparison .b (readJob s).stateExtent (readJob s).destinationOffset
       then [3, 4] else [3, 4, 5, 6, 7]) a t at check
  refine ⟨t, load.trans check, endPC, tMem.trans aMem, tLive, ?_⟩
  rw [tRegs]
  let j := readJob s
  let r := (s.regs.set .r10 j.count).set .r11 j.destinationOffset
  change (if comparison .b j.stateExtent j.destinationOffset then r.set .rax j.stateExtent
      else (r.set .rax j.stateExtent).set .rax (j.stateExtent - j.destinationOffset)) =
    r.set .rax (if comparison .b j.stateExtent j.destinationOffset then j.stateExtent
      else j.stateExtent - j.destinationOffset)
  cases comparison .b j.stateExtent j.destinationOffset <;> rfl

def sourceSites (r : Regs) : List Site :=
  (if comparison .b r.rax r.r9 then [25, 26] else [25, 26, 27, 28, 29]) ++
    if machineRoom r.r9 r.r10 r.rax then [30, 31] else []

theorem validateSource {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 25)
    (jump : canonical (sitePC base 50) = true) :
    let room := machineRoom s.regs.r9 s.regs.r10 s.regs.rax
    ∃ t, Run base (sourceSites s.regs) s t ∧ t.rip = sitePC base (if room then 32 else 50) ∧
      t.mem = s.mem ∧ t.ms = none ∧ (room = true →
        t.regs.rsi = s.regs.rsi + s.regs.r9 ∧
        t.regs.rdx = s.regs.rdx + s.regs.r11 ∧ t.regs.r10 = s.regs.r10) := by
  dsimp only
  obtain ⟨a, check, atAddress, aLive, aMem, aRegs⟩ := checkRoom .source image live pc jump
  change Run base (if comparison .b s.regs.rax s.regs.r9 then [25, 26] else [25, 26, 27, 28, 29]) s a at check
  have saved : a.regs.rsi = s.regs.rsi ∧ a.regs.rdx = s.regs.rdx ∧
      a.regs.r9 = s.regs.r9 ∧ a.regs.r11 = s.regs.r11 ∧ a.regs.r10 = s.regs.r10 := by
    rw [aRegs]
    change _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  change _ = sitePC base (if machineRoom s.regs.r9 s.regs.r10 s.regs.rax then 30 else 50) at atAddress
  cases fit : machineRoom s.regs.r9 s.regs.r10 s.regs.rax
  · refine ⟨a, ?_, ?_, aMem, aLive, fun h => Bool.noConfusion h⟩
    · simpa only [sourceSites, fit, Bool.false_eq_true, if_false, List.append_nil] using check
    · simpa only [fit, Bool.false_eq_true, if_false] using atAddress
  · have ready : a.rip = sitePC base 30 := by simpa only [fit, if_true] using atAddress
    obtain ⟨t, form, endPC, tLive, tMem, src, dst, count⟩ := formAddresses (aMem ▸ image) aLive ready
    refine ⟨t, ?_, endPC, tMem.trans aMem, tLive, fun _ => ⟨?_, ?_, count.trans saved.2.2.2.2⟩⟩
    · simpa only [sourceSites, fit, if_true] using check.trans form
    · rw [src, saved.1, saved.2.2.1]
    · rw [dst, saved.2.1, saved.2.2.2.1]

theorem useStateSource {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 23) :
    ∃ t, Run base [23, 24] s t ∧ t.rip = sitePC base 25 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = (s.regs.set .rsi s.regs.rdx).set .rax (readJob s).stateExtent := by
  obtain ⟨first, atExtent, aLive, aMem, aRegs⟩ :=
    registerStep (next := 24) .within (by rfl) image live pc
  obtain ⟨second, atEnd, tLive, tMem, tRegs⟩ :=
    descriptorStep (next := 25) .sameExtent (by rfl) (aMem ▸ image) aLive atExtent
  refine ⟨_, first.trans second, atEnd, tMem.trans aMem, tLive, ?_⟩
  rw [tRegs, aRegs, aMem]
  rfl

def modeSites (r : Regs) : List Site :=
  if r.rcx = 0#64 then [11, 12]
  else if r.rcx ≠ 1#64 then [11, 12, 13, 14] else [11, 12, 13, 14, 15, 16]

def overlapSites (r : Regs) : List Site :=
  if comparison .be r.r11 r.r9 then [17, 18] else [17, 18, 19, 20, 21, 22]

abbrev badMode (r : Regs) : Prop :=
  r.rcx ≠ 1#64 ∨ r.rax ≠ 0#64

def acceptedSourceMode (r : Regs) : Prop :=
  r.rcx = 0#64 ∨
    (¬ badMode r ∧ machineForwardSafe r.r9 r.r11 r.r10 = true)

def selectionSites (r : Regs) : List Site :=
  modeSites r ++
    if r.rcx = 0#64 ∨ badMode r then []
    else overlapSites r ++
      if machineForwardSafe r.r9 r.r11 r.r10 then [23, 24] else []

theorem selectSource {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 11)
    (orderedJump : canonical (sitePC base 23) = true)
    (separateJump : canonical (sitePC base 25) = true)
    (invalidJump : canonical (sitePC base 52) = true) :
    ∃ t, Run base (selectionSites s.regs) s t ∧
      t.mem = s.mem ∧ t.ms = none ∧
      (acceptedSourceMode s.regs → t.rip = sitePC base 25 ∧
        t.regs.rsi = (if s.regs.rcx = 0#64 then s.regs.rsi else s.regs.rdx) ∧
        t.regs.rax = (if s.regs.rcx = 0#64 then s.regs.rax else (readJob s).stateExtent) ∧
        t.regs.rdx = s.regs.rdx ∧ t.regs.r9 = s.regs.r9 ∧
        t.regs.r11 = s.regs.r11 ∧ t.regs.r10 = s.regs.r10) ∧
      (¬ acceptedSourceMode s.regs → t.rip = sitePC base 52) := by
  obtain ⟨a, routing, next, aRegs, aMem, aLive⟩ := chooseMode image live pc separateJump invalidJump
  change Run base (modeSites s.regs) s a at routing
  change _ = sitePC base (if s.regs.rcx = 0#64 then 25 else if badMode s.regs then 52 else 17) at next
  by_cases separate : s.regs.rcx = 0#64
  · refine ⟨a, ?_, aMem, aLive, ?_, fun h => (h (.inl separate)).elim⟩
    · simpa [selectionSites, separate] using routing
    · intro _
      rw [if_pos separate] at next
      rw [if_pos separate, if_pos separate]
      rw [aRegs]
      exact ⟨next, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [if_neg separate] at next
  by_cases bad : badMode s.regs
  · refine ⟨a, ?_, aMem, aLive, ?_, fun _ => ?_⟩
    · simpa [selectionSites, bad] using routing
    · intro h
      exact (h.elim separate (fun h => h.1 bad)).elim
    · simpa only [if_pos bad] using next
  have atOverlap : a.rip = sitePC base 17 := by simpa only [if_neg bad] using next
  obtain ⟨b, check, afterOverlap, bMem, bLive, bRegs⟩ :=
    checkOverlap (aMem ▸ image) aLive atOverlap orderedJump invalidJump
  rw [aRegs] at afterOverlap bRegs check
  change Run base (overlapSites s.regs) a b at check
  by_cases safe : machineForwardSafe s.regs.r9 s.regs.r11 s.regs.r10 = true
  · have atState : b.rip = sitePC base 23 := by simpa only [if_pos safe] using afterOverlap
    obtain ⟨t, use, atSource, tMem, tLive, tRegs⟩ :=
      useStateSource ((bMem.trans aMem) ▸ image) bLive atState
    refine ⟨t, ?_, tMem.trans (bMem.trans aMem), tLive, ?_,
      fun h => (h (.inr ⟨bad, safe⟩)).elim⟩
    · simpa [selectionSites, separate, bad, safe] using routing.trans (check.trans use)
    intro _
    have descriptor : readJob b = readJob s := by
      unfold readJob
      rw [bMem, aMem]
      rcases bRegs with plain | scratch
      · rw [plain]
      · rw [scratch]
        rfl
    rw [if_neg separate, if_neg separate, tRegs, descriptor]
    rcases bRegs with plain | scratch
    · rw [plain]
      exact ⟨atSource, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [scratch]
      exact ⟨atSource, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨b, ?_, bMem.trans aMem, bLive, ?_, fun _ => ?_⟩
    · simpa [selectionSites, separate, bad, safe] using routing.trans check
    · intro h
      exact (h.elim separate (fun h => safe h.2)).elim
    · simpa only [if_neg safe] using afterOverlap

def callPlan (s : Cpu) : Nat × Option (Word × Word × Word) :=
  wordPlan (readJob s) s.regs.rsi s.regs.rdx

def planSite (p : Nat × Option (Word × Word × Word)) : Site :=
  if p.1 = 1 then 50 else if p.1 = 2 then 52 else 32

def selectionRegs (j : WordJob) : Regs :=
  { (default : Regs) with
    rcx := j.mode
    rax := j.sourceExtent
    r9 := j.sourceOffset
    r11 := j.destinationOffset
    r10 := j.count }

def sourceRegs (j : WordJob) : Regs :=
  { (selectionRegs j) with rax := if j.mode = 0#64 then j.sourceExtent else j.stateExtent }

def validationSites (j : WordJob) : List Site :=
  destinationSites j ++
    if machineRoom j.destinationOffset j.count j.stateExtent then
      [8, 9, 10] ++ selectionSites (selectionRegs j) ++
        (if j.mode = 0#64 ∨ ((j.mode = 1#64 ∧ j.sourceExtent = 0#64) ∧
            machineForwardSafe j.sourceOffset j.destinationOffset j.count = true)
          then sourceSites (sourceRegs j) else [])
    else []

private theorem validationSiteBounds (j : WordJob) (r c : Regs) (i : Site) :
    i ∈ destinationSites j ++ [8, 9, 10] ++ selectionSites r ++ sourceSites c → i.val < 32 := by
  unfold destinationSites selectionSites modeSites overlapSites sourceSites
  simp only [List.mem_append]
  repeat' split
  all_goals simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  all_goals intro h
  all_goals
    repeat' first
    | (rcases h with h | h)
    | subst i
  all_goals decide

set_option maxRecDepth 4096 in
theorem validate {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (canonicalCode : ∀ i : Site, canonical (sitePC base i) = true) :
    ∃ t, Run base (validationSites (readJob s)) s t ∧ t.rip = sitePC base (planSite (callPlan s)) ∧
      t.mem = s.mem ∧ t.ms = none ∧ (∀ i ∈ validationSites (readJob s), i.val < 32) ∧
      ∀ src dst count, (callPlan s).2 = some (src, dst, count) →
        t.regs.rsi = src ∧ t.regs.rdx = dst ∧ t.regs.r10 = count := by
  let j := readJob s
  let fit := machineRoom j.destinationOffset j.count j.stateExtent
  obtain ⟨a, destination, atDest, aMem, aLive, aRegs⟩ :=
    validateDestination image live pc (canonicalCode 50)
  change a.rip = sitePC base (if fit then 8 else 50) at atDest
  by_cases enough : fit = true
  · rw [if_pos enough] at atDest
    obtain ⟨b, descriptor, atMode, bLive, bMem, bRegs⟩ :=
      readSource (aMem ▸ image) aLive atDest
    rw [aRegs, aMem] at bRegs
    have fields : b.regs.rcx = j.mode ∧ b.regs.rax = j.sourceExtent ∧
        b.regs.r9 = j.sourceOffset ∧ b.regs.r11 = j.destinationOffset ∧
        b.regs.r10 = j.count ∧ b.regs.rsi = s.regs.rsi ∧ b.regs.rdx = s.regs.rdx ∧
        b.regs.rdi = s.regs.rdi := by
      rw [bRegs]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have bJob : readJob b = j := by
      unfold readJob
      rw [bMem, aMem, fields.2.2.2.2.2.2.2]
      rfl
    obtain ⟨c, selection, cMem, cLive, selected, rejected⟩ :=
      selectSource ((bMem.trans aMem) ▸ image) bLive atMode
        (canonicalCode 23) (canonicalCode 25) (canonicalCode 52)
    have sameSelection : selectionSites b.regs = selectionSites (selectionRegs j) := by
      simp only [selectionSites, modeSites, overlapSites, badMode, selectionRegs,
        fields.1, fields.2.1, fields.2.2.1, fields.2.2.2.1, fields.2.2.2.2.1]
      rfl
    rw [sameSelection] at selection
    have cInitial : c.mem = s.mem := cMem.trans (bMem.trans aMem)
    have agrees : acceptedSourceMode b.regs ↔
        j.mode = 0#64 ∨ ((j.mode = 1#64 ∧ j.sourceExtent = 0#64) ∧
          machineForwardSafe j.sourceOffset j.destinationOffset j.count = true) := by
      simp only [acceptedSourceMode, fields.1, fields.2.1, fields.2.2.1,
        fields.2.2.2.1, fields.2.2.2.2.1, not_or, Decidable.not_not]
    change machineRoom j.destinationOffset j.count j.stateExtent = true at enough
    by_cases accepted : acceptedSourceMode b.regs
    · obtain ⟨atSource, cSrc, cExtent, cDst, cOff, cDOff, cCount⟩ := selected accepted
      rw [fields.1, fields.2.2.2.2.2.1, fields.2.2.2.2.2.2.1] at cSrc
      rw [fields.1, fields.2.1, bJob] at cExtent
      rw [fields.2.2.2.2.2.2.1] at cDst
      rw [fields.2.2.1] at cOff
      rw [fields.2.2.2.1] at cDOff
      rw [fields.2.2.2.2.1] at cCount
      obtain ⟨t, source, endPC, tMem, tLive, addresses⟩ :=
        validateSource (cInitial ▸ image) cLive atSource (canonicalCode 50)
      rw [cExtent, cOff, cCount] at endPC addresses
      have p : callPlan s =
          (if machineRoom j.sourceOffset j.count (if j.mode = 0#64 then j.sourceExtent else j.stateExtent)
            then (0, some ((if j.mode = 0#64 then s.regs.rsi else s.regs.rdx) + j.sourceOffset,
                 s.regs.rdx + j.destinationOffset, j.count))
            else (1, none)) := by
        change wordPlan j s.regs.rsi s.regs.rdx = _
        rcases agrees.mp accepted with sep | ⟨⟨same, zero⟩, safe⟩
        · simp [wordPlan, enough, sep]
        · simp [wordPlan, enough, same, zero, safe]
      have sameSource : sourceSites c.regs = sourceSites (sourceRegs j) := by
        simp only [sourceSites, sourceRegs, selectionRegs, cExtent, cOff, cCount]
        rfl
      rw [sameSource] at source
      have shape : machineRoom j.destinationOffset j.count j.stateExtent = true := enough
      have yes := agrees.mp accepted
      have full : Run base (validationSites j) s t := by
        simpa only [validationSites, shape, if_true, if_pos yes, List.append_assoc] using
          destination.trans (descriptor.trans (selection.trans source))
      refine ⟨t, full, ?_, tMem.trans cInitial, tLive, ?_, ?_⟩
      · rw [p]
        cases fitSource : machineRoom j.sourceOffset j.count
          (if j.mode = 0#64 then j.sourceExtent else j.stateExtent)
        · simpa only [fitSource, Bool.false_eq_true, if_false, planSite] using endPC
        · simpa only [fitSource, if_true, planSite] using endPC
      · intro i member
        change i ∈ validationSites j at member
        exact validationSiteBounds j (selectionRegs j) (sourceRegs j) i (by
          simp only [validationSites, shape, if_true, if_pos yes, List.mem_append] at member
          simp only [List.mem_append]
          rcases member with enter | (enter | enter) | enter
          · exact .inl (.inl (.inl enter))
          · exact .inl (.inl (.inr enter))
          · exact .inl (.inr enter)
          · exact .inr enter)
      · intro src dst count planned
        rw [p] at planned
        by_cases fitSource : machineRoom j.sourceOffset j.count
          (if j.mode = 0#64 then j.sourceExtent else j.stateExtent) = true
        · obtain ⟨srcEq, dstEq, countEq⟩ := addresses fitSource
          rw [if_pos fitSource] at planned
          injection planned with equal
          cases equal
          rw [srcEq, dstEq, countEq, cSrc, cDst, cDOff]
          exact ⟨rfl, rfl, rfl⟩
        · rw [if_neg fitSource] at planned
          cases planned
    · have notSeparate : j.mode ≠ 0#64 := fun h => accepted (agrees.mpr (.inl h))
      have invalid : j.mode ≠ 1#64 ∨ j.sourceExtent ≠ 0#64 ∨
          (!machineForwardSafe j.sourceOffset j.destinationOffset j.count) = true := by
        by_cases mode : j.mode = 1#64
        · by_cases empty : j.sourceExtent = 0#64
          · have noSafe : machineForwardSafe j.sourceOffset j.destinationOffset j.count ≠ true :=
              fun yes => accepted (agrees.mpr (.inr ⟨⟨mode, empty⟩, yes⟩))
            exact .inr (.inr (by simp [Bool.eq_false_iff.mpr noSafe]))
          · exact .inr (.inl empty)
        · exact .inl mode
      have p : callPlan s = (2, none) := by
        change wordPlan j _ _ = _
        unfold wordPlan
        rw [enough]
        simp only [Bool.not_true, Bool.false_eq_true, if_false]
        rw [if_neg (show j.mode ≠ (0 : Word) from notSeparate)]
        rw [if_pos (show j.mode ≠ (1 : Word) ∨ j.sourceExtent ≠ (0 : Word) ∨
          (!machineForwardSafe j.sourceOffset j.destinationOffset j.count) = true from invalid)]
      have denied := fun h => accepted (agrees.mpr h)
      have full : Run base (validationSites j) s c := by
        simpa only [validationSites, enough, if_true, if_neg denied, List.append_nil, List.append_assoc] using
          destination.trans (descriptor.trans selection)
      refine ⟨c, full, ?_, cInitial, cLive, ?_, ?_⟩
      · rw [p]
        exact rejected accepted
      · intro i member
        change i ∈ validationSites j at member
        exact validationSiteBounds j (selectionRegs j) (sourceRegs j) i (by
          simp only [validationSites, enough, if_true, if_neg denied, List.append_nil, List.mem_append] at member
          simp only [List.mem_append]
          rcases member with enter | enter | enter
          · exact .inl (.inl (.inl enter))
          · exact .inl (.inl (.inr enter))
          · exact .inl (.inr enter))
      · rw [p]
        intro _ _ _ h
        cases h
  · have p : callPlan s = (1, none) := by
      change wordPlan j _ _ = _
      have no : machineRoom j.destinationOffset j.count j.stateExtent = false :=
        Bool.eq_false_iff.mpr enough
      simp [wordPlan, no]
    have no : machineRoom j.destinationOffset j.count j.stateExtent ≠ true := enough
    have full : Run base (validationSites j) s a := by
      simpa only [validationSites, if_neg no, List.append_nil] using destination
    refine ⟨a, full, ?_, aMem, aLive, ?_, ?_⟩
    · rw [p]
      simpa only [if_neg enough] using atDest
    · intro i member
      change i ∈ validationSites j at member
      exact validationSiteBounds j (selectionRegs j) (sourceRegs j) i (by
        simp only [validationSites, if_neg no, List.append_nil] at member
        simp only [List.mem_append]
        exact .inl (.inl (.inl member)))
    · rw [p]
      intro _ _ _ h
      cases h

end Libp2p.Copy.X86_64
