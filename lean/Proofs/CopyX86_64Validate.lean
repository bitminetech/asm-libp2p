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

theorem selectSource {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 11)
    (orderedJump : canonical (sitePC base 23) = true)
    (separateJump : canonical (sitePC base 25) = true)
    (invalidJump : canonical (sitePC base 52) = true) :
    ∃ sites t, Run base sites s t ∧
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
  · refine ⟨_, a, routing, aMem, aLive, ?_, fun h => (h (.inl separate)).elim⟩
    intro _
    rw [if_pos separate] at next
    rw [if_pos separate, if_pos separate]
    rw [aRegs]
    exact ⟨next, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [if_neg separate] at next
  by_cases bad : badMode s.regs
  · refine ⟨_, a, routing, aMem, aLive, ?_, fun _ => ?_⟩
    · intro h
      exact (h.elim separate (fun h => h.1 bad)).elim
    · simpa only [if_pos bad] using next
  have atOverlap : a.rip = sitePC base 17 := by simpa only [if_neg bad] using next
  obtain ⟨b, check, afterOverlap, bMem, bLive, bRegs⟩ :=
    checkOverlap (aMem ▸ image) aLive atOverlap orderedJump invalidJump
  rw [aRegs] at afterOverlap bRegs
  by_cases safe : machineForwardSafe s.regs.r9 s.regs.r11 s.regs.r10 = true
  · have atState : b.rip = sitePC base 23 := by simpa only [if_pos safe] using afterOverlap
    obtain ⟨t, use, atSource, tMem, tLive, tRegs⟩ :=
      useStateSource ((bMem.trans aMem) ▸ image) bLive atState
    refine ⟨_, t, routing.trans (check.trans use), tMem.trans (bMem.trans aMem), tLive, ?_,
      fun h => (h (.inr ⟨bad, safe⟩)).elim⟩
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
  · refine ⟨_, b, routing.trans check, bMem.trans aMem, bLive, ?_, fun _ => ?_⟩
    · intro h
      exact (h.elim separate (fun h => safe h.2)).elim
    · simpa only [if_neg safe] using afterOverlap

end Libp2p.Copy.X86_64
