import Proofs.VarintGetARM64Replay

namespace Libp2p.VarintGet.ARM64

open Arm64

def terminalValue (s : State) (byte : UInt8) : OutputWords :=
  if byte = 0 then (s.readReg64 (.gpr 5), s.readReg64 .x3)
  else if (byte = 128 ∨ byte = 129) ∧ s.readReg64 (.gpr 8) = 10 then (0, 0)
  else (0, -1)

def terminalSites (s : State) (byte : UInt8) : List Site :=
  if byte = 0 then [17]
  else if byte = 128 ∨ byte = 129 then
    if s.readReg64 (.gpr 8) = 10 then [17, 18, 19, 20, 21, 22, 26, 27]
    else [17, 18, 19, 20, 21, 22, 23, 24, 25]
  else [17, 18, 19, 20, 23, 24, 25]

private theorem terminal_zero (base : Word) (s : State) (byte : UInt8)
    (value : s.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64) :
    stepAt base 17 s =
      (if byte = 0 then s.setPC (s.pc + 44) else s.advancePC) := by
  have reg32 : s.readReg .W32 (.gpr 6) = byte.toBitVec.zeroExtend 64 := by
    change ((s.readReg64 (.gpr 6)).truncate 32).zeroExtend 64 = _
    rw [value]
    have padding (v : BitVec 8) : ((v.zeroExtend 64).truncate 32).zeroExtend 64 = v.zeroExtend 64 := by
      decide +revert +kernel
    exact padding _
  have iffZero : byte.toBitVec.zeroExtend 64 = 0#64 ↔ byte = 0 := by
    have widen (v : BitVec 8) : v.zeroExtend 64 = 0#64 ↔ v = 0#8 := by decide +revert +kernel
    rw [widen]
    exact UInt8.toBitVec_inj
  change (if (s.readReg .W32 (.gpr 6) == 0#64) then s.setPC (s.pc + 44) else s.advancePC) = _
  rw [reg32]
  simp only [beq_iff_eq, iffZero]

private theorem terminal_masks (base : Word) (s : State) (byte : UInt8)
    (value : s.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64) :
    stepAt base 18 s =
      (s.writeReg64 (.gpr 6) ((byte.toBitVec &&& 254).zeroExtend 64)).advancePC := by
  change (program base).evalInst
    (.logicalImm .W32 .AND (.gpr 6) (.gpr 6) 0x000000fe000000fe) s = _
  simp only [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.writeReg]
  have read32 : s.readReg .W32 (.gpr 6) =
      ((s.readReg64 (.gpr 6)).truncate 32).zeroExtend 64 := rfl
  rw [read32, value]
  have exactMask (v : BitVec 8) :
      ((((((v.zeroExtend 64).truncate 32).zeroExtend 64 &&& 0x000000fe000000fe#64).truncate 32).zeroExtend 64).truncate 32).zeroExtend 64 =
        (v &&& 254).zeroExtend 64 := by decide +revert +kernel
  exact congrArg (fun v => (s.writeReg64 (.gpr 6) v).advancePC) (exactMask _)

private def terminalCompare (s : State) : State :=
  (s.setPState (AddWithCarry32 ((s.readReg64 (.gpr 6)).truncate 32) (~~~(128#32)) true).2).advancePC

private theorem terminal_cmp (base : Word) (s : State) : stepAt base 19 s = terminalCompare s := by
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 6) 128 false) s = _
  simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64,
    State.readReg, terminalCompare]
  rfl

private theorem terminal_branch (base : Word) (s : State) (byte : UInt8)
    (value : s.readReg64 (.gpr 6) = (byte.toBitVec &&& 254).zeroExtend 64) :
    stepAt base 20 (terminalCompare s) =
      if byte = 128 ∨ byte = 129 then (terminalCompare s).advancePC
      else (terminalCompare s).setPC ((terminalCompare s).pc + 12) := by
  have flag : (terminalCompare s).pstate.z = decide (byte = 128 ∨ byte = 129) := by
    change (AddWithCarry32 ((s.readReg64 (.gpr 6)).truncate 32) (~~~(128#32)) true).2.z = _
    rw [value]
    have z (x : BitVec 8) :
        (AddWithCarry32 ((x.zeroExtend 64).truncate 32) (~~~(128#32)) true).2.z = (x == 128) := by
      unfold AddWithCarry32
      dsimp only
      decide +revert +kernel
    rw [z]
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq, decide_eq_true_eq] using terminal_mask byte
  change (if !(terminalCompare s).pstate.z then
    (terminalCompare s).setPC ((terminalCompare s).pc + 12) else (terminalCompare s).advancePC) = _
  rw [flag]
  by_cases h : byte = 128 ∨ byte = 129 <;> simp [h]

private def originalCompare (s : State) : State :=
  (s.setPState (Libp2p.VarintPut.ARM64.compareFlags (s.readReg64 (.gpr 8)) 10)).advancePC

private theorem original_cmp (base : Word) (s : State) :
    stepAt base 21 s = originalCompare s := compare_imm base s (.gpr 8) 10

private theorem original_branch (base : Word) (s : State) :
    stepAt base 22 (originalCompare s) =
      if s.readReg64 (.gpr 8) = 10 then
        (originalCompare s).setPC ((originalCompare s).pc + 16)
      else (originalCompare s).advancePC := by
  exact branch_eq base (originalCompare s) (s.readReg64 (.gpr 8)) 10 16 rfl

private def maskState (s : State) (byte : UInt8) : State :=
  (s.advancePC.writeReg64 (.gpr 6) ((byte.toBitVec &&& 254).zeroExtend 64)).advancePC

private def terminalNonzero (s : State) (byte : UInt8) : State :=
  let compared := terminalCompare (maskState s byte)
  if byte = 128 ∨ byte = 129 then compared.advancePC else compared.setPC (compared.pc + 12)

private def nonzeroSites : List Site := [17, 18, 19, 20]

private theorem terminal_nonzero_replay (base : Word) (s : State) (byte : UInt8)
    (value : s.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64) (nonzero : byte ≠ 0) :
    (replay base nonzeroSites s).1 = terminalNonzero s byte := by
  have first : stepAt base 17 s = s.advancePC := by rw [terminal_zero _ _ _ value, if_neg nonzero]
  have masked : stepAt base 18 s.advancePC = maskState s byte := terminal_masks base _ byte value
  have branch := terminal_branch base (maskState s byte) byte rfl
  simp only [nonzeroSites, replay, first, masked, terminal_cmp, branch, terminalNonzero]

private theorem pcNext (base : Word) (offset : BitVec 64) (s : State)
    (pc : s.pc = base + offset) : s.pc + 4#64 = base + (offset + 4#64) := by
  rw [pc, BitVec.add_assoc]

private theorem terminal_nonzero_valid (base : Word) (s : State) (byte : UInt8)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 68)
    (value : s.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64) (nonzero : byte ≠ 0) :
    ValidPath base nonzeroSites s := by
  have first : stepAt base 17 s = s.advancePC := by rw [terminal_zero _ _ _ value, if_neg nonzero]
  have masked : stepAt base 18 s.advancePC = maskState s byte := terminal_masks base _ byte value
  have firstPc := pcNext base 68 s pc
  have maskedPc := pcNext base 72 s.advancePC firstPc
  have comparedPc := pcNext base 76 (maskState s byte) maskedPc
  simp only [nonzeroSites, ValidPath, first, masked, terminal_cmp]
  refine ⟨⟨loaded, running, pc, ?_⟩, ⟨loaded, running, firstPc, ?_⟩,
    ⟨loaded, running, maskedPc, ?_⟩, ⟨loaded, running, comparedPc, ?_⟩, trivial⟩
  all_goals
    intro access inEvent
    exact False.elim (List.not_mem_nil (a := access) inEvent)

private theorem terminal_nonzero_pc (base : Word) (s : State) (byte : UInt8)
    (pc : s.pc = base + 68) :
    (terminalNonzero s byte).pc = base + (if byte = 128 ∨ byte = 129 then 84 else 92) := by
  have pcAfter (distance : Word) : base + 68 + 4 + 4 + 4 + distance = base + (80 + distance) := by
    rw [← BitVec.add_assoc base 80 distance]
    have h : base + 68 + 4 + 4 + 4 = base + 80 := by simp only [BitVec.add_assoc] <;> rfl
    rw [h]
  unfold terminalNonzero
  by_cases h : byte = 128 ∨ byte = 129
  · rw [if_pos h]
    change s.pc + 4 + 4 + 4 + 4 = _
    rw [pc, if_pos h]
    exact pcAfter 4
  · rw [if_neg h]
    change s.pc + 4 + 4 + 4 + 12 = _
    rw [pc, if_neg h]
    exact pcAfter 12

private theorem terminal_nonzero_frame (s : State) (byte : UInt8) :
    let t := terminalNonzero s byte
    t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
    t.readReg64 (.gpr 8) = s.readReg64 (.gpr 8) := by
  unfold terminalNonzero
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def originalSites : List Site := [21, 22]

private def terminalOriginal (s : State) : State :=
  if s.readReg64 (.gpr 8) = 10 then (originalCompare s).setPC ((originalCompare s).pc + 16)
  else (originalCompare s).advancePC

private theorem terminal_original_replay (base : Word) (s : State) :
    (replay base originalSites s).1 = terminalOriginal s := by
  simp only [originalSites, replay, original_cmp, original_branch, terminalOriginal]

private theorem terminal_original_valid (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 84) :
    ValidPath base originalSites s := by
  have pc1 := pcNext base 84 s pc
  simp only [originalSites, ValidPath, original_cmp]
  refine ⟨⟨loaded, running, pc, ?_⟩, ⟨loaded, running, pc1, ?_⟩, trivial⟩
  all_goals
    intro access inEvent
    exact False.elim (List.not_mem_nil (a := access) inEvent)

private theorem terminal_original_pc (base : Word) (s : State) (pc : s.pc = base + 84) :
    (terminalOriginal s).pc = base + (if s.readReg64 (.gpr 8) = 10 then 104 else 92) := by
  have pcAfter (distance : Word) : base + 84 + 4 + distance = base + (88 + distance) := by
    rw [← BitVec.add_assoc base 88 distance]
    have h : base + 84 + 4 = base + 88 := by simp only [BitVec.add_assoc] <;> rfl
    rw [h]
  unfold terminalOriginal
  by_cases h : s.readReg64 (.gpr 8) = 10
  · rw [if_pos h]
    change s.pc + 4 + 16 = _
    rw [pc, if_pos h]
    exact pcAfter 16
  · rw [if_neg h]
    change s.pc + 4 + 4 = _
    rw [pc, if_neg h]
    exact pcAfter 4

private theorem terminal_original_frame (s : State) :
    let t := terminalOriginal s
    t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.readReg64 .x2 = s.readReg64 .x2 ∧ t.readReg64 .lr = s.readReg64 .lr := by
  unfold terminalOriginal
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- State needed by the common output store after classifying the prefix. -/
structure Ready (base : Word) (source result : State) (words : OutputWords) : Prop where
  pc : result.pc = base + 112
  value : result.readReg64 (.gpr 5) = words.1
  count : result.readReg64 .x3 = words.2
  mem : result.mem = source.mem
  status : result.status = source.status
  sp : result.sp = source.sp
  output : result.readReg64 .x2 = source.readReg64 .x2
  returnAddress : result.readReg64 .lr = source.readReg64 .lr

theorem Ready.prepend {base : Word} {s t u : State} {words : OutputWords}
    (ready : Ready base t u words) (mem : t.mem = s.mem) (status : t.status = s.status)
    (sp : t.sp = s.sp) (output : t.readReg64 .x2 = s.readReg64 .x2)
    (ret : t.readReg64 .lr = s.readReg64 .lr) :
    Ready base s u words :=
  ⟨ready.pc, ready.value, ready.count, ready.mem.trans mem, ready.status.trans status,
    ready.sp.trans sp, ready.output.trans output, ready.returnAddress.trans ret⟩

private def truncateSites : List Site := [26, 27]
private def malformedSites : List Site := [23, 24, 25]

private theorem truncate_path (base : Word) (s : State) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 104) :
    ValidPath base truncateSites s ∧ Ready base s (replay base truncateSites s).1 (0, 0) := by
  have first : stepAt base 26 s = withZero s (.gpr 5) := rfl
  have pc1 := pcNext base 104 s pc
  have pc2 := pcNext base 108 (withZero s (.gpr 5)) pc1
  constructor
  · simp only [truncateSites, ValidPath, first]
    refine ⟨⟨loaded, running, pc, ?_⟩, ⟨loaded, running, pc1, ?_⟩, trivial⟩
    all_goals
      intro access inEvent
      exact False.elim (List.not_mem_nil (a := access) inEvent)
  · exact ⟨pc2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem malformed_path (base : Word) (s : State) (loaded : HasImage base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 92) :
    ValidPath base malformedSites s ∧ Ready base s (replay base malformedSites s).1 (0, -1) := by
  let t := withZero s (.gpr 5)
  have first : stepAt base 23 s = t := rfl
  let u := (t.writeReg64 .x3 (-1)).advancePC
  have second : stepAt base 24 t = u := rfl
  have pc1 := pcNext base 92 s pc
  have pc2 := pcNext base 96 t pc1
  have pc3 : u.pc + 12#64 = base + (100 + 12#64) := by
    change u.pc = base + 100#64 at pc2
    rw [pc2, BitVec.add_assoc]
    rfl
  constructor
  · simp only [malformedSites, ValidPath, first, second]
    refine ⟨⟨loaded, running, pc, ?_⟩, ⟨loaded, running, pc1, ?_⟩,
      ⟨loaded, running, pc2, ?_⟩, trivial⟩
    all_goals
      intro access inEvent
      exact False.elim (List.not_mem_nil (a := access) inEvent)
  · exact ⟨pc3, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem prependPath (base : Word) {front suffix : List Site} {s t : State}
    {words : OutputWords} (start : ValidPath base front s)
    (reached : (replay base front s).1 = t)
    (tail : ValidPath base suffix t ∧ Ready base t (replay base suffix t).1 words)
    (mem : t.mem = s.mem) (status : t.status = s.status) (sp : t.sp = s.sp)
    (output : t.readReg64 .x2 = s.readReg64 .x2) (ret : t.readReg64 .lr = s.readReg64 .lr) :
    ValidPath base (front ++ suffix) s ∧ Ready base s (replay base (front ++ suffix) s).1 words := by
  obtain ⟨tailValid, tailReady⟩ := tail
  constructor
  · apply (validPath_append base front suffix s).mpr
    exact ⟨start, reached.symm ▸ tailValid⟩
  · have finish : (replay base (front ++ suffix) s).1 = (replay base suffix t).1 := by
      rw [replay_append]
      simp only [reached]
    exact finish.symm ▸ tailReady.prepend mem status sp output ret

set_option maxHeartbeats 700000 in
theorem terminal_path (base : Word) (s : State) (byte : UInt8)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 68)
    (value : s.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64) :
    ValidPath base (terminalSites s byte) s ∧
      Ready base s (replay base (terminalSites s byte) s).1 (terminalValue s byte) := by
  by_cases zero : byte = 0
  · simp only [terminalSites, terminalValue, zero, if_true]
    have accepted : stepAt base 17 s = s.setPC (s.pc + 44) := by rw [terminal_zero _ _ _ value, if_pos zero]
    constructor
    · refine ⟨⟨loaded, running, pc, ?_⟩, trivial⟩
      intro access inEvent
      exact False.elim (List.not_mem_nil (a := access) inEvent)
    · simp only [replay, accepted]
      have afterPc : s.pc + 44#64 = base + (68 + 44#64) := by rw [pc, BitVec.add_assoc]
      exact ⟨afterPc, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have start := terminal_nonzero_valid base s byte loaded running pc value zero
    let t := terminalNonzero s byte
    have reached : (replay base nonzeroSites s).1 = t := terminal_nonzero_replay base s byte value zero
    rcases terminal_nonzero_frame s byte with ⟨tm, ts, tsp, tout, tret, original⟩
    have originalT : t.readReg64 (.gpr 8) = s.readReg64 (.gpr 8) := original
    have tLoaded : HasImage base t.mem := tm ▸ loaded
    have tRunning : t.status = .Running := ts.trans running
    by_cases shortByte : byte = 128 ∨ byte = 129
    · have atOriginal : t.pc = base + 84 := by
        simpa only [shortByte, if_true] using terminal_nonzero_pc base s byte pc
      have mid := terminal_original_valid base t tLoaded tRunning atOriginal
      let u := terminalOriginal t
      have reachedOriginal : (replay base originalSites t).1 = u := terminal_original_replay base t
      rcases terminal_original_frame t with ⟨um, us, usp, uout, uret⟩
      have uLoaded : HasImage base u.mem := um ▸ tLoaded
      have uRunning : u.status = .Running := us.trans tRunning
      by_cases ten : s.readReg64 (.gpr 8) = 10
      · have atTruncate : u.pc = base + 104 := by
          have h := terminal_original_pc base t atOriginal
          rw [originalT, if_pos ten] at h
          exact h
        obtain ⟨rest, result⟩ := truncate_path base u uLoaded uRunning atTruncate
        have path : terminalSites s byte = nonzeroSites ++ (originalSites ++ truncateSites) := by
          simp only [terminalSites, zero, if_false, shortByte, ten, if_true]
          rfl
        have out : terminalValue s byte = (0, 0) := by rw [terminalValue, if_neg zero, if_pos (And.intro shortByte ten)]
        rw [path, out]
        exact prependPath base start reached
          (prependPath base mid reachedOriginal ⟨rest, result⟩ um us usp uout uret)
          tm ts tsp tout tret
      · have atMalformed : u.pc = base + 92 := by
          have h := terminal_original_pc base t atOriginal
          rw [originalT, if_neg ten] at h
          exact h
        obtain ⟨rest, result⟩ := malformed_path base u uLoaded uRunning atMalformed
        have path : terminalSites s byte = nonzeroSites ++ (originalSites ++ malformedSites) := by
          simp only [terminalSites, zero, if_false, shortByte, ten, if_true]
          rfl
        have out : terminalValue s byte = (0, -1) := by rw [terminalValue, if_neg zero, if_neg (fun h => ten h.2)]
        rw [path, out]
        exact prependPath base start reached
          (prependPath base mid reachedOriginal ⟨rest, result⟩ um us usp uout uret)
          tm ts tsp tout tret
    · have atMalformed : t.pc = base + 92 := by
        simpa only [shortByte, if_false] using terminal_nonzero_pc base s byte pc
      obtain ⟨rest, result⟩ := malformed_path base t tLoaded tRunning atMalformed
      have path : terminalSites s byte = nonzeroSites ++ malformedSites := by
        simp only [terminalSites, zero, if_false, shortByte]
        rfl
      have out : terminalValue s byte = (0, -1) := by rw [terminalValue, if_neg zero, if_neg (fun h => shortByte h.1)]
      rw [path, out]
      exact prependPath base start reached ⟨rest, result⟩ tm ts tsp tout tret

end Libp2p.VarintGet.ARM64
