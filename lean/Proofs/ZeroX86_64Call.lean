import Proofs.ZeroX86_64Memory

namespace Libp2p.Zero.X86_64

open X86

theorem finishPayload (wide : Bool) {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base (loopSite wide)) (zero : s.regs.rax = 0#64)
    (all : ∀ i, canonical (sitePC base i) = true)
    (separate : Separated base s.regs.rsi s.regs.r8.toNat) :
    let n := s.regs.r8.toNat
    let words := if wide then n / 8 else 0
    ∃ t, Run base (loopSites wide n) s t ∧ dataLog (loopSites wide n) s = loopData wide n s.regs.rsi ∧ t.rip = sitePC base 24 ∧ t.ms = none ∧
      t.mem = payload s.mem s.regs.rsi n words ∧ ImageLoaded base t.mem ∧
      t.regs.rsp = s.regs.rsp ∧ t.regs.rax = 0#64 := by
  cases wide
  · have permitted : CanStore false base s.regs.rsi s.regs.r8.toNat := by
      intro i small k code j byte
      change j < 1 at byte
      have hz : j = 0 := by omega
      subst j
      simpa [width] using separate k code i small
    simpa [payload, storeMany] using finishBytes image live entry zero all permitted
  · have permitted : CanStore true base s.regs.rsi (s.regs.r8.toNat / 8) := by
      intro i small k code j word
      change j < 8 at word
      change base + BitVec.ofNat 64 k ≠ (s.regs.rsi + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact separate k code (8 * i + j) (by omega)
    have tail : CanStore false base (s.regs.rsi + BitVec.ofNat 64 (8 * (s.regs.r8.toNat / 8)))
        (s.regs.r8.toNat - s.regs.r8.toNat / 8 * 8) := by
      intro i small k code j byte
      change j < 1 at byte
      change base + BitVec.ofNat 64 k ≠
        ((s.regs.rsi + BitVec.ofNat 64 (8 * (s.regs.r8.toNat / 8))) + BitVec.ofNat 64 (1 * i)) +
          BitVec.ofNat 64 j
      simp only [Nat.one_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact separate k code _ (by omega)
    exact finishWords image live entry zero all permitted tail

def readySites (j : WordJob) : List Site :=
  [8, 9, 10, 11] ++ loopSites (decide (j.offset &&& 7#64 = 0#64)) j.count.toNat ++ [24]

def callSites (j : WordJob) : List Site :=
  validationSites j ++ (if valid j then readySites j else [25, 26])

def returnAddress (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def destination (s : Cpu) : Val := s.regs.rsi + (descriptor s).offset

def outputMemory (s : Cpu) : Mem :=
  let j := descriptor s
  if valid j then payload s.mem (destination s) j.count.toNat
    (if j.offset &&& 7#64 = 0#64 then j.count.toNat / 8 else 0)
  else s.mem

def callData (j : WordJob) (job dst stack : Val) : List Access :=
  validationData j job ++
    (if valid j then loopData (decide (j.offset &&& 7#64 = 0#64)) j.count.toNat dst else []) ++
    [(false, stack, 8)]

theorem call {base : Val} {s : Cpu} (image : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base 0) (all : ∀ i, canonical (sitePC base i) = true)
    (returnCanonical : canonical (returnAddress s) = true)
    (separate : valid (descriptor s) = true → Separated base (destination s) (descriptor s).count.toNat)
    (stackApart : valid (descriptor s) = true → ∀ i < 8, ∀ j < (descriptor s).count.toNat,
      s.regs.rsp + BitVec.ofNat 64 i ≠ destination s + BitVec.ofNat 64 j) :
    ∃ t, Run base (callSites (descriptor s)) s t ∧
      dataLog (callSites (descriptor s)) s = callData (descriptor s) s.regs.rdi (destination s) s.regs.rsp ∧ t.rip = returnAddress s ∧
      t.mem = outputMemory s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.regs.rax = (if valid (descriptor s) then 0#64 else 1#64) := by
  let j := descriptor s
  obtain ⟨u, front, frontData, rip, memory, running, stack, pointer, offset, count⟩ :=
    validate image live entry (all 25)
  have resident : ImageLoaded base u.mem := memory ▸ image
  change u.rip = sitePC base (if valid j then 8 else 25) at rip
  by_cases good : valid j = true
  · rw [if_pos good] at rip
    obtain ⟨v, dispatchRun, vpc, vm, vlive, vregs⟩ := dispatch resident running rip (all 18)
    have start : v.regs.rsi = destination s := by
      rw [vregs]
      change u.regs.rsi + u.regs.rdx = _
      rw [pointer, offset]
      rfl
    have remaining : v.regs.r8 = j.count := by rw [vregs]; exact count good
    let wide := decide (j.offset &&& 7#64 = 0#64)
    have atLoop : v.rip = sitePC base (loopSite wide) := by
      dsimp only [wide]; rwa [offset] at vpc
    have apart : Separated base v.regs.rsi v.regs.r8.toNat := by
      rw [start, remaining]
      exact separate good
    have zero : v.regs.rax = 0#64 := by rw [vregs]
    obtain ⟨w, steps, wdata, wpc, wlive, wm, loaded, wsp, result⟩ :=
      finishPayload wide (vm ▸ resident) vlive atLoop zero all apart
    have words : (if wide then v.regs.r8.toNat / 8 else 0) * 8 ≤ v.regs.r8.toNat := by
      split <;> omega
    have retStack : w.regs.rsp = s.regs.rsp := by rw [wsp, vregs]; exact stack
    have stable : w.mem.readSize .q w.regs.rsp = returnAddress s := by
      rw [wm, retStack, start, vm, memory]
      apply payloadReturnWord _ _ _ _ _ words
      rw [remaining]
      exact stackApart good
    obtain ⟨t, ret, returned, regs, mem, alive⟩ :=
      returnFetched true loaded wlive wpc (stable ▸ returnCanonical)
    refine ⟨t, ?_, ?_, returned.trans stable, ?_, alive, ?_, ?_⟩
    · rw [remaining] at steps
      simpa only [callSites, show descriptor s = j by rfl, good, if_true, readySites,
        wide, List.append_assoc] using front.trans (dispatchRun.trans (steps.trans ret))
    · simp only [callSites, show descriptor s = j by rfl, if_pos good, readySites, List.append_assoc]
      rw [front.dataAppend]
      change Run base [8, 9, 10, 11] u v at dispatchRun
      have quiet : dataLog [8, 9, 10, 11] u = [] := rfl
      have last : dataLog [24] w = [(false, s.regs.rsp, 8)] := by
        change [(false, w.regs.rsp, 8)] = _
        rw [retStack]
      rw [← remaining, dispatchRun.dataAppend, steps.dataAppend, quiet, wdata, last]
      rw [callData, if_pos good, start, remaining, frontData]
      simp [wide, List.append_assoc]
      rfl
    · rw [mem, wm, start, vm, memory, remaining]
      unfold outputMemory
      simp only [show descriptor s = j by rfl, good, if_true, wide, decide_eq_true_eq]
    · rw [regs, retStack]
    · rw [regs]
      simpa only [show descriptor s = j by rfl, good, if_true] using result
  · have atReject : u.rip = sitePC base 25 := by simpa only [good, if_false] using rip
    have stable : u.mem.readSize .q u.regs.rsp = returnAddress s := by
      rw [memory, stack]
      rfl
    obtain ⟨t, ret, returned, regs, mem, alive⟩ :=
      rejected resident running atReject (stable ▸ returnCanonical)
    refine ⟨t, ?_, ?_, returned.trans stable, ?_, alive, ?_, ?_⟩
    · simpa only [callSites, show descriptor s = j by rfl, good, if_false] using front.trans ret
    · rw [callSites, if_neg good, front.dataAppend, frontData, callData, if_neg good]
      have last : dataLog [25, 26] u = [(false, s.regs.rsp, 8)] := by
        change [(false, (step instructions[25]! u).regs.rsp, 8)] = _
        have eff := (rejectCode u running).2.1
        change (step instructions[25]! u).regs = _ at eff
        rw [eff]
        exact congrArg (fun sp : Val => [(false, sp, 8)]) stack
      simp [last]
    · simpa [outputMemory, show descriptor s = j by rfl, good] using mem.trans memory
    · rw [regs, stack]
    · rw [regs]
      simp only [show descriptor s = j by rfl, good, Bool.false_eq_true, if_false]

end Libp2p.Zero.X86_64
