import Proofs.VarintGetX86_64Replay

namespace Libp2p.VarintGet.X86_64

open X86
open ShellSize.X86_64 (mov_store return_step zero_reg32 mov_imm)

def finishSites : List Site := [31, 32, 33, 34]

def storeResult (s : Cpu) (src : GPR) (disp width : Val) : Cpu :=
  ({ s with mem := s.mem.writeSize .q (s.regs.get .rdx + disp) (s.regs.get src) }).setRip
    (s.rip + width)

def storedResult (s : Cpu) : Cpu := storeResult (storeResult s .r8 0 3) .r9 8 4

def terminalState (s : Cpu) (target : Val) : Cpu :=
  let t := clear (storedResult s) .rax 2
  (t.setReg .q .rsp (s.regs.get .rsp + 8)).setRip target

theorem site_value (s : Cpu) (run : s.ms = none) :
    stepAt 31 s = storeResult s .r8 0 3 := mov_store _ _ _ _ _ run

theorem site_count (s : Cpu) (run : s.ms = none) :
    stepAt 32 (storeResult s .r8 0 3) = storedResult s :=
  mov_store _ _ _ _ _ (show (storeResult s .r8 0 3).ms = none from run)

theorem site_status (s : Cpu) (run : s.ms = none) :
    stepAt 33 (storedResult s) = clear (storedResult s) .rax 2 :=
  zero_reg32 _ _ _ (show (storedResult s).ms = none from run)

theorem finish_replay (s : Cpu) (target : Val) (run : s.ms = none)
    (ret : (storedResult s).mem.readSize .q (s.regs.get .rsp) = target)
    (canonicalRet : canonical target = true) :
    (replay finishSites s).1 = terminalState s target := by
  simp only [finishSites, replay, site_value s run, site_count s run, site_status s run]
  let t := clear (storedResult s) .rax 2
  change step ⟨.ret, 1⟩ t = _
  have stackWord : t.mem.readSize .q (t.regs.get .rsp) = target := ret
  rw [return_step t (show t.ms = none from run) (by rw [stackWord]; exact canonicalRet), stackWord]
  rfl

theorem finish_valid (base : Val) (s : Cpu) (atFinish : ValidAt base 31 s)
    (first : ImageLoaded base (storeResult s .r8 0 3).mem)
    (both : ImageLoaded base (storedResult s).mem) : ValidPath base finishSites s := by
  obtain ⟨loaded, running, pc⟩ := atFinish
  simp only [finishSites, ValidPath, site_value s running, site_count s running, site_status s running,
    ValidAt, clear_memory, clear_running, clear_pc]
  change (ImageLoaded base s.mem ∧ s.ms = none ∧ s.rip = _) ∧
    (ImageLoaded base (storeResult s .r8 0 3).mem ∧ s.ms = none ∧ s.rip + 3 = _) ∧
    (ImageLoaded base (storedResult s).mem ∧ s.ms = none ∧ s.rip + 3 + 4 = _) ∧
    (ImageLoaded base (storedResult s).mem ∧ s.ms = none ∧ s.rip + 3 + 4 + 2 = _) ∧ True
  simp only [loaded, running, first, both, pc, true_and, and_true, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl⟩

def truncateSites : List Site := [29, 30]
def malformedSites : List Site := [26, 27, 28]

def truncated (s : Cpu) : Cpu := clear (clear s .r8 3) .r9 3

def markedMalformed (s : Cpu) : Cpu :=
  let t := clear s .r8 3
  (t.setReg .q .r9 (-1)).setRip (t.rip + 7)

theorem site_clear_trunc_value (s : Cpu) (run : s.ms = none) :
    stepAt 29 s = clear s .r8 3 := zero_reg32 _ _ _ run

theorem site_clear_trunc_count (s : Cpu) (run : s.ms = none) :
    stepAt 30 (clear s .r8 3) = truncated s :=
  zero_reg32 _ _ _ (show (clear s .r8 3).ms = none from run)

theorem site_clear_bad_value (s : Cpu) (run : s.ms = none) :
    stepAt 26 s = clear s .r8 3 := zero_reg32 _ _ _ run

theorem site_mark_bad_count (s : Cpu) (run : s.ms = none) :
    stepAt 27 (clear s .r8 3) = markedMalformed s :=
  mov_imm _ _ _ _ _ (show (clear s .r8 3).ms = none from run)

theorem truncate_replay (base : Val) (s : Cpu) (atTruncate : ValidAt base 29 s) :
    ValidPath base truncateSites s ∧
    (replay truncateSites s).1 = truncated s ∧ ValidAt base 31 (truncated s) := by
  obtain ⟨loaded, running, pc⟩ := atTruncate
  have next : (clear s .r8 3).rip = base + BitVec.ofNat 64 offsets[30] := by
    rw [clear_pc, pc, BitVec.add_assoc]
    rfl
  have finish : (truncated s).rip = base + BitVec.ofNat 64 offsets[31] := by
    rw [truncated, clear_pc, next, BitVec.add_assoc]
    rfl
  simp only [truncateSites, replay, ValidPath, site_clear_trunc_value s running,
    site_clear_trunc_count s running, ValidAt, truncated, clear_running, clear_memory, loaded,
    running, pc, next, true_and, and_true]
  exact ⟨rfl, finish⟩

theorem jump_relative (s : Cpu) (disp : Val) (len : Nat) (run : s.ms = none) :
    step ⟨.jmp (.rel disp), len⟩ s =
      s.setRipChecked (s.rip + BitVec.ofNat 64 len + disp) := by
  simp [step, Cpu.stopped, Op.lockIllegal, run]

theorem malformed_replay (base : Val) (s : Cpu) (atMalformed : ValidAt base 26 s)
    (target : canonical (base + 105) = true) :
    ValidPath base malformedSites s ∧
      (replay malformedSites s).1 = (markedMalformed s).setRip (base + 105) ∧
      ValidAt base 31 ((markedMalformed s).setRip (base + 105)) := by
  obtain ⟨loaded, running, pc⟩ := atMalformed
  have next : (clear s .r8 3).rip = base + BitVec.ofNat 64 offsets[27] := by
    rw [clear_pc, pc, BitVec.add_assoc]
    rfl
  have jumpPC : (markedMalformed s).rip = base + BitVec.ofNat 64 offsets[28] := by
    change (clear s .r8 3).rip + 7 = _
    rw [next, BitVec.add_assoc]
    rfl
  have jumped : stepAt 28 (markedMalformed s) = (markedMalformed s).setRip (base + 105) := by
    change step ⟨.jmp (.rel 6), 2⟩ (markedMalformed s) = _
    rw [jump_relative _ _ _ (show (markedMalformed s).ms = none from running), jumpPC]
    simp only [BitVec.add_assoc]
    exact ShellSize.X86_64.checked_branch _ _ target
  refine ⟨?_, ?_, loaded, running, rfl⟩
  · exact ⟨⟨loaded, running, pc⟩,
      by rw [site_clear_bad_value s running]
         exact ⟨loaded, running, next⟩,
      by rw [site_clear_bad_value s running, site_mark_bad_count s running]
         exact ⟨loaded, running, jumpPC⟩,
      trivial⟩
  · simp only [malformedSites, replay, site_clear_bad_value s running,
      site_mark_bad_count s running, jumped]

end Libp2p.VarintGet.X86_64
