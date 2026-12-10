import Proofs.VarintGetARM64Terminal

namespace Libp2p.VarintGet.ARM64

open Arm64

def afterGroupSites (byte : UInt8) : List Site :=
  groupSites ++ if byte.toNat < 128 then [16] else []

structure GroupEffect (s t : State) (index : Nat) (byte : UInt8) : Prop where
  accumulator : t.readReg64 (.gpr 5) = addGroup byte index (s.readReg64 (.gpr 5))
  shift : t.readReg64 (.gpr 4) = s.readReg64 (.gpr 4) + 7
  count : t.readReg64 .x3 = s.readReg64 .x3
  source : t.readReg64 .x0 = s.readReg64 .x0
  staged : t.readReg64 .x1 = s.readReg64 .x1
  original : t.readReg64 (.gpr 8) = s.readReg64 (.gpr 8)
  mem : t.mem = s.mem
  status : t.status = s.status
  sp : t.sp = s.sp
  output : t.readReg64 .x2 = s.readReg64 .x2
  returnAddress : t.readReg64 .lr = s.readReg64 .lr

theorem GroupEffect.setPC {s t : State} {index : Nat} {byte : UInt8}
    (effect : GroupEffect s t index byte) (pc : Word) : GroupEffect s (t.setPC pc) index byte :=
  ⟨effect.accumulator, effect.shift, effect.count, effect.source, effect.staged, effect.original,
    effect.mem, effect.status, effect.sp, effect.output, effect.returnAddress⟩

theorem after_group (base : Word) (s : State) (index : Nat) (byte : UInt8)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 44)
    (value : s.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64)
    (shift : s.readReg64 (.gpr 4) = BitVec.ofNat 64 (7 * index)) (small : index < 9) :
    ValidPath base (afterGroupSites byte) s ∧
      let t := (replay base (afterGroupSites byte) s).1
      GroupEffect s t index byte ∧ t.pc = base + (if byte.toNat < 128 then 112 else 20) := by
  let a := accumulate base s
  have normal := accumulate_effect base s index byte value shift small
  obtain ⟨valueOut, shiftOut, _, count, src, staged, output, original, ret, mem, status, sp, headPc⟩ :=
    normal
  have group := group_valid base s index byte loaded running pc value shift small
  have groupReplay := group_replay base s byte index value shift small
  have head : a.pc = base + 60 := by
    change a.pc = s.pc + 16 at headPc
    rw [headPc, pc]
    have plus (b : Word) : b + 44 + 16 = b + 60 := by simp only [BitVec.add_assoc] <;> rfl
    exact plus base
  have same : GroupEffect s a index byte :=
    ⟨valueOut, shiftOut, count, src, staged, original, mem, status, sp, output, ret⟩
  by_cases clear : byte.toNat < 128
  · have groupRun : (replay base groupSites s).1 = a.advancePC := by
      rw [groupReplay, if_pos clear]
    have jmp : (replay base [16] a.advancePC).1 =
        a.advancePC.setPC (a.advancePC.pc + 48) := rfl
    have atJump : a.advancePC.pc = base + 64 := by
      change a.pc + 4 = _
      rw [head]
      have plus (b : Word) : b + 60 + 4 = b + 64 := by simp only [BitVec.add_assoc] <;> rfl
      exact plus base
    have path : afterGroupSites byte = groupSites ++ [16] := by
      simp only [afterGroupSites, if_pos clear]
    rw [path, replay_append]
    simp only [groupRun]
    constructor
    · apply (validPath_append base groupSites [16] s).mpr
      refine ⟨group, ?_⟩
      rw [groupRun]
      refine ⟨⟨mem ▸ loaded, status.trans running, atJump, ?_⟩, trivial⟩
      intro access inEvent
      exact False.elim (List.not_mem_nil (a := access) inEvent)
    · rw [jmp]
      refine ⟨(same.setPC (a.pc + 4)).setPC (a.advancePC.pc + 48), ?_⟩
      change a.advancePC.pc + 48 = _
      rw [atJump, if_pos clear]
      have plus (b : Word) : b + 64 + 48 = b + 112 := by simp only [BitVec.add_assoc] <;> rfl
      exact plus base
  · have groupRun : (replay base groupSites s).1 = a.setPC (a.pc - 40) := by
      rw [groupReplay, if_neg clear]
    have path : afterGroupSites byte = groupSites := by
      simp only [afterGroupSites, if_neg clear, List.append_nil]
    rw [path]
    constructor
    · exact group
    · rw [groupRun]
      refine ⟨same.setPC (a.pc - 40), ?_⟩
      change a.pc - 40 = _
      rw [head, if_neg clear]
      have minus (b : Word) : b + 60 - 40 = b + 20 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      exact minus base

structure LoopInput (base : Word) (s : State) (index original : Nat) (input : List UInt8) : Prop where
  loaded : HasImage base s.mem
  running : s.status = .Running
  pc : s.pc = base + 20
  originalFits : original < 2^64
  stagedBound : index + input.length ≤ 10
  logicalBound : index + input.length ≤ original
  start : s.readReg64 .x3 = BitVec.ofNat 64 index
  shift : s.readReg64 (.gpr 4) = BitVec.ofNat 64 (7 * index)
  staged : s.readReg64 .x1 = BitVec.ofNat 64 (index + input.length)
  originalExtent : s.readReg64 (.gpr 8) = BitVec.ofNat 64 original
  readable : ∀ offset : Fin input.length,
    s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (index + offset.val)) 1 = true
  bytes : ∀ offset : Fin input.length,
    s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 (index + offset.val)) = input[offset.val].toBitVec

private theorem incIndex (index : Nat) : BitVec.ofNat 64 index + 1 = BitVec.ofNat 64 (index + 1) := by
  rw [BitVec.ofNat_add]
  rfl

private theorem incShift (index : Nat) :
    BitVec.ofNat 64 (7 * index) + 7 = BitVec.ofNat 64 (7 * (index + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  rfl

private theorem toNatInside {n : Nat} (bound : n ≤ 10) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem read_prefix (base : Word) (s : State) (index original : Nat) (byte : UInt8)
    (rest : List UInt8) (call : LoopInput base s index original (byte :: rest)) :
    ValidPath base readSites s ∧
      let t := (replay base readSites s).1
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.readReg64 .x1 = s.readReg64 .x1 ∧ t.readReg64 .x2 = s.readReg64 .x2 ∧
      t.readReg64 .x3 = BitVec.ofNat 64 (index + 1) ∧
      t.readReg64 (.gpr 4) = s.readReg64 (.gpr 4) ∧ t.readReg64 (.gpr 5) = s.readReg64 (.gpr 5) ∧
      t.readReg64 (.gpr 6) = byte.toBitVec.zeroExtend 64 ∧
      t.readReg64 (.gpr 8) = s.readReg64 (.gpr 8) ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.pc = base + (if index = 9 then 68 else 44) := by
  have inside : (s.readReg64 .x3).toNat < (s.readReg64 .x1).toNat := by
    rw [call.start, call.staged, toNatInside (by have := call.stagedBound; omega), toNatInside call.stagedBound]
    simp
  have grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true := by
    rw [call.start]
    exact call.readable ⟨0, by simp⟩
  have present : s.mem.read8 (s.readReg64 .x0 + s.readReg64 .x3) = byte.toBitVec := by
    rw [call.start]
    exact call.bytes ⟨0, by simp⟩
  have count : s.readReg64 .x3 + 1 = BitVec.ofNat 64 (index + 1) := by rw [call.start, incIndex]
  have nth : (s.readReg64 .x3 + 1 = 10) ↔ index = 9 := by
    constructor
    · intro eq
      have numbers := congrArg BitVec.toNat (count.symm.trans eq)
      rw [toNatInside (by have := call.stagedBound; simp at this; omega)] at numbers
      change index + 1 = 10 at numbers
      omega
    · intro eq
      rw [count, eq]
      rfl
  refine ⟨read_valid base s call.loaded call.running call.pc inside grant, ?_⟩
  obtain ⟨mem, status, sp, source, staged, output, next, shift, acc, value, extent, ret, pc⟩ :=
    read_effect base s call.pc inside grant
  rw [count] at next
  rw [present] at value
  exact ⟨mem, status, sp, source, staged, output, next, shift, acc, value, extent, ret,
    by simpa only [nth] using pc⟩

def prefixAccesses (source : Word) : Nat → Nat → List Access
  | _, 0 => []
  | index, remaining + 1 =>
    ⟨source + BitVec.ofNat 64 index, 1, false⟩ :: prefixAccesses source (index + 1) remaining

private theorem prefix_events (base : Word) (s : State) (index original : Nat) (byte : UInt8)
    (rest : List UInt8) (call : LoopInput base s index original (byte :: rest)) :
    accesses (replay base readSites s).2 = prefixAccesses (s.readReg64 .x0) index 1 := by
  have inside : (s.readReg64 .x3).toNat < (s.readReg64 .x1).toNat := by
    rw [call.start, call.staged, toNatInside (by have := call.stagedBound; omega), toNatInside call.stagedBound]
    simp
  rw [read_accesses base s inside, call.start]
  rfl

private theorem group_quiet (base : Word) (s : State) (byte : UInt8) :
    accesses (replay base (afterGroupSites byte) s).2 = [] := by
  apply quiet_replay
  unfold afterGroupSites
  split <;> decide

private theorem terminal_quiet (base : Word) (s : State) (byte : UInt8) :
    accesses (replay base (terminalSites s byte) s).2 = [] := by
  apply quiet_replay
  unfold terminalSites
  split
  · decide
  · split
    · split <;> decide
    · decide

set_option maxHeartbeats 500000 in
theorem execute_loop (base : Word) (slots index original : Nat) (input : List UInt8)
    (s : State) (bound : index + slots = 9) (call : LoopInput base s index original input) :
    ∃ sites, ValidPath base sites s ∧ Ready base s (replay base sites s).1
      (stagedLoop slots index (s.readReg64 (.gpr 5)) (original - index) input) ∧
      sites.map (fun site => 4 * site.val) = loopSites slots (original - index) input ∧
      accesses (replay base sites s).2 = prefixAccesses (s.readReg64 .x0) index (reads slots input) := by
  induction slots generalizing index input s with
  | zero =>
    cases input with
    | nil =>
      have exhausted : (s.readReg64 .x1).toNat ≤ (s.readReg64 .x3).toNat := by
        rw [call.staged, call.start, List.length_nil, Nat.add_zero]
        exact Nat.le_refl _
      obtain ⟨value, count, mem, status, sp, out, ret, pc⟩ := empty_result base s call.pc exhausted
      exact ⟨emptySites, empty_valid base s call.loaded call.running call.pc exhausted,
        ⟨pc, value, count, mem, status, sp, out, ret⟩, rfl, rfl⟩
    | cons byte rest =>
      obtain ⟨valid, rm, rs, rsp, _, _, rout, count, _, acc, value, extent, rret, pc⟩ :=
        read_prefix base s index original byte rest call
      let t := (replay base readSites s).1
      have nine : index = 9 := by omega
      have tenth : t.pc = base + 68 := by simpa only [nine, if_true] using pc
      obtain ⟨tail, ready⟩ := terminal_path base t byte (rm ▸ call.loaded)
        (rs.trans call.running) tenth value
      have originalWord : t.readReg64 (.gpr 8) = BitVec.ofNat 64 original := extent.trans call.originalExtent
      have logical : 10 ≤ original := by have := call.logicalBound; simp at this; omega
      have exactLength : t.readReg64 (.gpr 8) = 10 ↔ original - index = 1 := by
        constructor
        · intro h
          have n := congrArg BitVec.toNat (originalWord.symm.trans h)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.originalFits] at n
          change original = 10 at n
          omega
        · intro h
          rw [originalWord, show original = 10 by omega]
          rfl
      have result : terminalValue t byte =
          stagedLoop 0 index (s.readReg64 (.gpr 5)) (original - index) (byte :: rest) := by
        unfold terminalValue stagedLoop
        rw [count, acc]
        by_cases zero : byte = 0
        · rw [if_pos zero, if_pos zero]
        · rw [if_neg zero, if_neg zero]
          by_cases small : byte = 128 ∨ byte = 129
          · by_cases len : original - index = 1
            · rw [if_pos ⟨small, exactLength.mpr len⟩, if_pos ⟨small, len⟩]
            · rw [if_neg (fun h => len (exactLength.mp h.2)), if_neg (fun h => len h.2)]
          · rw [if_neg (fun h => small h.1), if_neg (fun h => small h.1)]
      rw [result] at ready
      obtain ⟨walk, put⟩ := prependPath base valid rfl ⟨tail, ready⟩ rm rs rsp rout rret
      refine ⟨readSites ++ terminalSites t byte, walk, put, ?_, ?_⟩
      · simp only [List.map_append, terminalSites, loopSites]
        by_cases zero : byte = 0
        · simp only [if_pos zero]
          rfl
        · simp only [if_neg zero]
          by_cases small : byte = 128 ∨ byte = 129
          · simp only [if_pos small]
            by_cases len : original - index = 1
            · simp only [if_pos (exactLength.mpr len), if_pos len]
              rfl
            · simp only [if_neg (fun h => len (exactLength.mp h)), if_neg len]
              rfl
          · simp only [if_neg small]
            rfl
      · rw [accesses_append, prefix_events base s index original byte rest call,
          terminal_quiet, List.append_nil]
        rfl
  | succ slots ih =>
    cases input with
    | nil =>
      have exhausted : (s.readReg64 .x1).toNat ≤ (s.readReg64 .x3).toNat := by
        rw [call.staged, call.start, List.length_nil, Nat.add_zero]
        exact Nat.le_refl _
      obtain ⟨value, count, mem, status, sp, out, ret, pc⟩ := empty_result base s call.pc exhausted
      exact ⟨emptySites, empty_valid base s call.loaded call.running call.pc exhausted,
        ⟨pc, value, count, mem, status, sp, out, ret⟩, rfl, rfl⟩
    | cons byte rest =>
      obtain ⟨valid, rm, rs, rsp, rsrc, rstage, rout, count, shift, acc, value, extent, rret, pc⟩ :=
        read_prefix base s index original byte rest call
      let t := (replay base readSites s).1
      have small : index < 9 := by omega
      have early : t.pc = base + 44 := by
        simpa only [if_neg (show index ≠ 9 by omega)] using pc
      obtain ⟨group, effect, gpc⟩ := after_group base t index byte (rm ▸ call.loaded)
        (rs.trans call.running) early value (shift.trans call.shift) small
      let u := (replay base (afterGroupSites byte) t).1
      have newlyAccumulated : u.readReg64 (.gpr 5) = addGroup byte index (s.readReg64 (.gpr 5)) :=
        effect.accumulator.trans (congrArg (addGroup byte index) acc)
      have newCount : u.readReg64 .x3 = BitVec.ofNat 64 (index + 1) := effect.count.trans count
      by_cases complete : byte.toNat < 128
      · have atResult : u.pc = base + 112 := by simpa only [if_pos complete] using gpc
        have ready : Ready base t u (addGroup byte index (s.readReg64 (.gpr 5)),
            BitVec.ofNat 64 (index + 1)) :=
          ⟨atResult, newlyAccumulated, newCount, effect.mem, effect.status, effect.sp,
            effect.output, effect.returnAddress⟩
        obtain ⟨walk, put⟩ := prependPath base valid rfl ⟨group, ready⟩ rm rs rsp rout rret
        refine ⟨readSites ++ afterGroupSites byte, walk, ?_, ?_, ?_⟩
        · simpa only [stagedLoop, if_pos complete] using put
        · simp only [List.map_append, loopSites, afterGroupSites, if_pos complete]
          rfl
        · rw [accesses_append, prefix_events base s index original byte rest call,
            group_quiet, List.append_nil]
          simp only [reads, if_pos complete]
      · have atLoop : u.pc = base + 20 := by simpa only [if_neg complete] using gpc
        have newMem : u.mem = s.mem := effect.mem.trans rm
        have newSrc : u.readReg64 .x0 = s.readReg64 .x0 := effect.source.trans rsrc
        have len : index + (byte :: rest).length = index + 1 + rest.length := by simp; omega
        have nextCall : LoopInput base u (index + 1) original rest := by
          refine ⟨newMem ▸ call.loaded, (effect.status.trans rs).trans call.running, atLoop,
            call.originalFits, len ▸ call.stagedBound, len ▸ call.logicalBound, newCount,
            ?_, ?_, (effect.original.trans extent).trans call.originalExtent, ?_, ?_⟩
          · rw [effect.shift, shift, call.shift, incShift]
          · rw [effect.staged, rstage, call.staged, len]
          · intro offset
            rw [newMem, newSrc, Nat.add_assoc index 1 offset.val]
            exact call.readable ⟨1 + offset.val, by simp; omega⟩
          · intro offset
            rw [newMem, newSrc]
            have exactAddress : index + 1 + offset.val = index + (offset.val + 1) := by omega
            rw [exactAddress]
            exact call.bytes ⟨offset.val + 1, by simp⟩
        obtain ⟨tail, validTail, ready, trace, dataTrace⟩ := ih (index + 1) rest u (by omega) nextCall
        have nextExtent : original - (index + 1) = original - index - 1 := by omega
        rw [newlyAccumulated, nextExtent] at ready
        obtain ⟨walk, put⟩ := prependPath base valid rfl
          (prependPath base group rfl ⟨validTail, ready⟩ effect.mem effect.status effect.sp
            effect.output effect.returnAddress)
          rm rs rsp rout rret
        refine ⟨readSites ++ (afterGroupSites byte ++ tail), walk, ?_, ?_, ?_⟩
        · simpa only [stagedLoop, if_neg complete] using put
        · simp only [List.map_append, loopSites, afterGroupSites, if_neg complete,
            List.append_nil, trace, nextExtent]
          rfl
        · rw [accesses_append, prefix_events base s index original byte rest call,
            accesses_append, group_quiet, List.nil_append]
          change prefixAccesses (s.readReg64 .x0) index 1 ++ accesses (replay base tail u).2 = _
          rw [dataTrace, newSrc]
          simp only [reads, if_neg complete, Nat.add_comm 1, prefixAccesses, List.cons_append, List.nil_append]

def ImageSeparate (base output : Word) : Prop :=
  ∀ site : Site, ∀ byte : Fin 4, ∀ dst : Fin 16,
    base + BitVec.ofNat 64 (4 * site.val) + BitVec.ofNat 64 byte.val ≠
      output + BitVec.ofNat 64 dst.val

private theorem afterResultImage (base : Word) (s : State)
    (loaded : HasImage base s.mem) (apart : ImageSeparate base (s.readReg64 .x2)) :
    HasImage base (resultMemory s) := by
  intro site
  obtain ⟨aligned, exec, fetched⟩ := loaded site
  let pc := base + BitVec.ofNat 64 (4 * site.val)
  have bytes (offset : Fin 4) :
      (resultMemory s).cells (pc + BitVec.ofNat 64 offset.val) =
        s.mem.cells (pc + BitVec.ofNat 64 offset.val) :=
    result_frame s _ (fun index inside => apart site offset ⟨index, inside⟩)
  have h0 : (resultMemory s).cells (pc + 0#64) = s.mem.cells (pc + 0#64) := bytes 0
  have h1 : (resultMemory s).cells (pc + 1#64) = s.mem.cells (pc + 1#64) := bytes 1
  have h2 : (resultMemory s).cells (pc + 2#64) = s.mem.cells (pc + 2#64) := bytes 2
  have h3 : (resultMemory s).cells (pc + 3#64) = s.mem.cells (pc + 3#64) := bytes 3
  refine ⟨aligned, ?_, ?_⟩
  · have same : (resultMemory s).canExec pc 4 = s.mem.canExec pc 4 := by
      simp [resultMemory, Memory.canExec, Memory.write64, Libp2p.VarintPut.ARM64.write8_allPerm]
    exact same.trans exec
  · have same : (resultMemory s).read32 pc = s.mem.read32 pc := by
      simp only [Memory.read32, Memory.read8, h0, h1, h2, h3]
    exact same.trans fetched

def finishSites : List Site := [28, 29, 30]

theorem finish_valid (base : Word) (s : State)
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 112)
    (first : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true)
    (apart : ImageSeparate base (s.readReg64 .x2)) :
    ValidPath base finishSites s := by
  let stored := (s.setMem (resultMemory s)).advancePC
  have afterStore : stepAt base 28 s = stored := store_result base s first second
  have afterStatus : stepAt base 29 stored = withZero stored .x0 := rfl
  have imageStill := afterResultImage base s loaded apart
  have pc1 : stored.pc = base + 116 := by
    change s.pc + 4#64 = base + (112 + 4#64)
    rw [pc, BitVec.add_assoc]
  have pc2 : (withZero stored .x0).pc = base + 120 := by
    change stored.pc + 4#64 = base + (116 + 4#64)
    rw [pc1, BitVec.add_assoc]
  simp only [finishSites, ValidPath, afterStore, afterStatus]
  refine ⟨⟨loaded, running, pc, ?_⟩, ⟨imageStill, running, pc1, ?_⟩,
    ⟨imageStill, running, pc2, ?_⟩, trivial⟩
  · intro access inEvent
    have same : (eventAt 28 s).2 = [⟨s.readReg64 .x2 + 0#64, 16, true⟩] := rfl
    rw [same, List.mem_singleton] at inEvent
    subst access
    simpa only [accessGranted, if_true, BitVec.add_zero] using And.intro first second
  · intro access inEvent
    exact False.elim (List.not_mem_nil (a := access) inEvent)
  · intro access inEvent
    exact False.elim (List.not_mem_nil (a := access) inEvent)

theorem finish_replay (base : Word) (s : State)
    (first : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (second : s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true) :
    (replay base finishSites s).1 =
      (((s.setMem (resultMemory s)).advancePC.writeReg64 .x0 0).advancePC).setPC
        (s.readReg64 .lr) := finish_effect base s first second

structure CallInput (base : Word) (s : State) (input : List UInt8) : Prop where
  image : HasImage base s.mem
  entry : s.pc = base
  running : s.status = .Running
  extentFits : input.length < 2^64
  readableStaged : s.mem.canRead (s.readReg64 .x1) 8 = true
  readableOriginal : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true
  stagedWord : s.mem.read64 (s.readReg64 .x1) = BitVec.ofNat 64 (staged input).length
  originalWord : s.mem.read64 (s.readReg64 .x1 + 8) = BitVec.ofNat 64 input.length
  readablePrefix : ∀ j : Fin (staged input).length,
    s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 j.val) 1 = true
  prefixBytes : ∀ j : Fin (staged input).length,
    s.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 j.val) = (staged input)[j.val].toBitVec
  writableValue : s.mem.canWrite (s.readReg64 .x2) 8 = true
  writableCount : s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true
  separateCode : ImageSeparate base (s.readReg64 .x2)
  separateReturn : ∀ site : Site,
    base + BitVec.ofNat 64 (4 * site.val) ≠ s.readReg64 .lr

theorem finish_accesses (base : Word) (s : State) :
    accesses (replay base finishSites s).2 = [⟨s.readReg64 .x2, 16, true⟩] := by
  have store : (eventAt 28 s).2 = [⟨s.readReg64 .x2 + 0#64, 16, true⟩] := rfl
  change (eventAt 28 s).2 ++ accesses (replay base [29, 30] (stepAt base 28 s)).2 = _
  rw [store, quiet_replay]
  · simp only [BitVec.add_zero]
    rfl
  · decide

def callAccesses (s : State) (input : List UInt8) : List Access :=
  [⟨s.readReg64 .x1 + 8, 8, false⟩, ⟨s.readReg64 .x1, 8, false⟩] ++
    prefixAccesses (s.readReg64 .x0) 0 (reads 9 (staged input)) ++
    [⟨s.readReg64 .x2, 16, true⟩]

def expectedWords (input : List UInt8) : OutputWords :=
  ((reference input).words.1.toBitVec, (reference input).words.2.toBitVec)

structure CallResult (base : Word) (s final : State) (input : List UInt8) (trace : List Event) : Prop where
  actual : Run (program base) s trace final
  returned : final.pc = s.readReg64 .lr
  firstReturn : ∀ event ∈ trace, event.1 ≠ s.readReg64 .lr
  status : final.status = s.status
  ok : final.readReg64 .x0 = 0
  stack : final.sp = s.sp
  output : final.mem = (s.mem.write64 (s.readReg64 .x2) (expectedWords input).1).write64
      (s.readReg64 .x2 + 8) (expectedWords input).2
  instructionTrace : trace.map Prod.fst = (callSites input).map (fun offset => base + BitVec.ofNat 64 offset)
  dataTrace : accesses trace = callAccesses s input

set_option maxHeartbeats 700000 in
theorem execute_call (base : Word) (s : State) (input : List UInt8)
    (call : CallInput base s input) : ∃ final trace, CallResult base s final input trace := by
  let t := loopStart s
  have tPc : t.pc = base + 20 := by
    change s.pc + 4 + 4 + 4 + 4 + 4 = _
    rw [call.entry]
    have h (p : Word) : p + 4 + 4 + 4 + 4 + 4 = p + 20 := by simp only [BitVec.add_assoc] <;> rfl
    exact h base
  have stagedLim := staged_length input
  have tCall : LoopInput base t 0 input.length (staged input) := by
    refine ⟨call.image, call.running, tPc, call.extentFits, by omega, by omega, rfl, rfl,
      ?_, call.originalWord, ?_, ?_⟩
    · simpa only [Nat.zero_add] using call.stagedWord
    · simpa only [Nat.zero_add] using call.readablePrefix
    · simpa only [Nat.zero_add] using call.prefixBytes
  have initial := entry_valid base s call.image call.running call.entry call.readableOriginal call.readableStaged
  have reached := entry_replay base s call.readableOriginal call.readableStaged
  obtain ⟨loopPath, loopValid, loopResult, exactLoop, exactData⟩ := execute_loop base 9 0 input.length
    (staged input) t (by decide) tCall
  have wordModel : stagedLoop 9 0 (t.readReg64 (.gpr 5)) (input.length - 0) (staged input) =
      expectedWords input := by
    change stagedLoop 9 0 0 input.length (staged input) = _
    exact staged_reference input
  rw [wordModel] at loopResult
  let u := (replay base loopPath t).1
  have uMem : u.mem = s.mem := loopResult.mem
  have uOutput : u.readReg64 .x2 = s.readReg64 .x2 := loopResult.output
  have uFirst : u.mem.canWrite (u.readReg64 .x2) 8 = true := by rw [uMem, uOutput]; exact call.writableValue
  have uSecond : u.mem.canWrite (u.readReg64 .x2 + 8) 8 = true := by rw [uMem, uOutput]; exact call.writableCount
  have uSeparate : ImageSeparate base (u.readReg64 .x2) := by rw [uOutput]; exact call.separateCode
  have uDone := finish_valid base u (uMem ▸ call.image) (loopResult.status.trans call.running)
    loopResult.pc uFirst uSecond uSeparate
  have front : ValidPath base (entrySites ++ loopPath) s :=
    (validPath_append base entrySites loopPath s).mpr ⟨initial, reached.symm ▸ loopValid⟩
  have frontState : (replay base (entrySites ++ loopPath) s).1 = u := by
    rw [replay_append]
    simp only [reached]
    rfl
  let sites := (entrySites ++ loopPath) ++ finishSites
  let final := (replay base sites s).1
  let trace := (replay base sites s).2
  have valid : ValidPath base sites s :=
    (validPath_append base (entrySites ++ loopPath) finishSites s).mpr
      ⟨front, frontState.symm ▸ uDone⟩
  have sameFinal : final =
      (((u.setMem (resultMemory u)).advancePC.writeReg64 .x0 0).advancePC).setPC
        (u.readReg64 .lr) := by
    unfold final sites
    rw [replay_append]
    simp only [frontState]
    exact finish_replay base u uFirst uSecond
  have sitesExact : sites.map (fun site => 4 * site.val) = callSites input := by
    simp only [sites, List.map_append, exactLoop, Nat.sub_zero, callSites]
    rfl
  have pcTrace := replay_pcs base sites s valid
  refine ⟨final, trace, ⟨validPath_run base sites s valid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [sameFinal]
    exact loopResult.returnAddress
  · intro event member
    have tv : trace.map Prod.fst = sites.map (fun site => base + BitVec.ofNat 64 (4 * site.val)) := pcTrace
    have visited : event.1 ∈ trace.map Prod.fst := List.mem_map.mpr ⟨event, member, rfl⟩
    rw [tv] at visited
    obtain ⟨site, _, address⟩ := List.mem_map.mp visited
    exact address ▸ call.separateReturn site
  · rw [sameFinal]
    exact loopResult.status
  · rw [sameFinal]
    rfl
  · rw [sameFinal]
    exact loopResult.sp
  · rw [sameFinal]
    change resultMemory u = _
    have value : u.readReg64 (.gpr 5) = (expectedWords input).1 := loopResult.value
    have count : u.readReg64 .x3 = (expectedWords input).2 := loopResult.count
    unfold resultMemory
    rw [value, count, uMem, uOutput]
  · change trace.map Prod.fst = _
    rw [← sitesExact, List.map_map]
    exact pcTrace
  · change accesses (replay base sites s).2 = callAccesses s input
    unfold sites
    rw [accesses_append, accesses_append, frontState, finish_accesses, uOutput,
      entry_accesses base s call.readableOriginal, reached, exactData]
    rfl

def PreservedReg (reg : Reg) : Prop :=
  reg ∉ [Reg.x0, .x1, .x3, .gpr 4, .gpr 5, .gpr 6, .gpr 7, .gpr 8]

private theorem write_restore (s : State) (r q : Reg) (v : Word) (apart : r ≠ q) :
    (s.writeReg64 r v).readReg64 q = s.readReg64 q := by
  cases r <;> cases q <;> simp_all [State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  case gpr.gpr a b =>
    by_cases ha : a = 31#5 <;> by_cases hb : b = 31#5 <;> simp [ha, hb, Ne.symm apart]

private theorem setPC_restore (s : State) (pc : Word) (q : Reg) :
    (s.setPC pc).readReg64 q = s.readReg64 q := by
  cases q <;> rfl

private theorem advance_restore (s : State) (q : Reg) : s.advancePC.readReg64 q = s.readReg64 q := by
  cases q <;> rfl

private theorem setFlags_restore (s : State) (flags : PState) (q : Reg) :
    (s.setPState flags).readReg64 q = s.readReg64 q := by
  cases q <;> rfl

private theorem setMem_restore (s : State) (mem : Memory) (q : Reg) :
    (s.setMem mem).readReg64 q = s.readReg64 q := by
  cases q <;> rfl

set_option maxHeartbeats 400000 in
private theorem eval_preserves_reg (base : Word) (s : State) (instruction : Instr)
    (leaf : instruction ∈ instructions)
    (grants : ∀ access ∈ dataAccesses s instruction, accessGranted s access)
    (reg : Reg) (keep : PreservedReg reg) :
    ((program base).evalInst instruction s).readReg64 reg = s.readReg64 reg := by
  have keep0 : Reg.x0 ≠ reg := fun h => keep (by simp [← h])
  have keep1 : Reg.x1 ≠ reg := fun h => keep (by simp [← h])
  have keep3 : Reg.x3 ≠ reg := fun h => keep (by simp [← h])
  have keep4 : Reg.gpr 4 ≠ reg := fun h => keep (by simp [← h])
  have keep5 : Reg.gpr 5 ≠ reg := fun h => keep (by simp [← h])
  have keep6 : Reg.gpr 6 ≠ reg := fun h => keep (by simp [← h])
  have keep7 : Reg.gpr 7 ≠ reg := fun h => keep (by simp [← h])
  have keep8 : Reg.gpr 8 ≠ reg := fun h => keep (by simp [← h])
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have grant : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true :=
      grants ⟨s.readReg64 .x1 + 8, 8, false⟩ (by simp [dataAccesses, evalAddrMode])
    rw [load_extent _ _ _ _ grant, advance_restore]
    exact write_restore _ _ _ _ keep8
  · have grant : s.mem.canRead (s.readReg64 .x1 + 0) 8 = true :=
      grants ⟨s.readReg64 .x1 + 0, 8, false⟩ (by simp [dataAccesses, evalAddrMode])
    rw [load_extent _ _ _ _ grant, advance_restore]
    exact write_restore _ _ _ _ keep1
  all_goals try
    first
    | rw [step_add_imm, advance_restore]
      first | exact write_restore _ _ _ _ keep3 | exact write_restore _ _ _ _ keep4
    | rw [step_add_reg, advance_restore]
      exact write_restore _ _ _ _ keep5
    | rw [compare_extent, advance_restore, setFlags_restore]
    | rw [compare_imm, advance_restore, setFlags_restore]
    | rfl
  all_goals try
    simp only [Program.evalInst, execInstWithSvc]
    split <;> simp_all only [setPC_restore, advance_restore]
    done
  all_goals try
    simp only [Program.evalInst, execInstWithSvc, execMoveWide]
    rw [advance_restore]
    first
    | exact write_restore _ _ _ _ keep0
    | exact write_restore _ _ _ _ keep3
    | exact write_restore _ _ _ _ keep4
    | exact write_restore _ _ _ _ keep5
  · have member : (⟨s.readReg64 .x0 + s.readReg64 .x3, 1, false⟩ : Access) ∈
        dataAccesses s (.ldr .W32 .B8 false (.gpr 6) (.RegOffset .x0 .x3 .UXTX 0)) := by
      simp [dataAccesses, evalAddrMode, extendVal]
    have grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true := grants _ member
    rw [load_group base s grant, advance_restore]
    exact write_restore _ _ _ _ keep6
  · simp only [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.writeReg]
    rw [advance_restore]
    exact write_restore _ _ _ _ keep7
  · simp only [Program.evalInst, execInstWithSvc, execDataProc2, State.writeReg]
    rw [advance_restore]
    exact write_restore _ _ _ _ keep7
  · simp only [Program.evalInst, execInstWithSvc, Bool.false_eq_true, if_false]
    split <;> simp only [setPC_restore, advance_restore]
  · simp only [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.writeReg]
    rw [advance_restore]
    exact write_restore _ _ _ _ keep6
  · have member : (⟨s.readReg64 .x2, 16, true⟩ : Access) ∈
        dataAccesses s (.stp .W64 (.gpr 5) .x3 (.Offset .x2 0)) := by
      simp [dataAccesses, evalAddrMode]
    have write : s.mem.canWrite (s.readReg64 .x2) 8 = true ∧
        s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true := grants _ member
    rw [store_result _ _ write.1 write.2, advance_restore, setMem_restore]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
set_option linter.unusedSimpArgs false in
private theorem eval_preserves_ambient (base : Word) (s : State) (instruction : Instr)
    (leaf : instruction ∈ instructions)
    (grants : ∀ access ∈ dataAccesses s instruction, accessGranted s access) :
    VarintPut.ARM64.ambient ((program base).evalInst instruction s) = VarintPut.ARM64.ambient s := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have grant : s.mem.canRead (s.readReg64 .x1 + 8) 8 = true :=
      grants ⟨s.readReg64 .x1 + 8, 8, false⟩ (by simp [dataAccesses, evalAddrMode])
    rw [load_extent _ _ _ _ grant]
    rfl
  · have grant : s.mem.canRead (s.readReg64 .x1 + 0) 8 = true :=
      grants ⟨s.readReg64 .x1 + 0, 8, false⟩ (by simp [dataAccesses, evalAddrMode])
    rw [load_extent _ _ _ _ grant]
    rfl
  · rfl
  · rfl
  · rfl
  · rw [compare_extent]
    rfl
  · simp only [Program.evalInst, execInstWithSvc, Bool.false_eq_true, if_false]
    split <;> rfl
  · have member : (⟨s.readReg64 .x0 + s.readReg64 .x3, 1, false⟩ : Access) ∈
        dataAccesses s (.ldr .W32 .B8 false (.gpr 6) (.RegOffset .x0 .x3 .UXTX 0)) := by
      simp [dataAccesses, evalAddrMode, extendVal]
    have grant : s.mem.canRead (s.readReg64 .x0 + s.readReg64 .x3) 1 = true := grants _ member
    rw [load_group base s grant]
    rfl
  · rw [step_add_imm]
    rfl
  · rw [compare_imm]
    rfl
  · simp only [Program.evalInst, execInstWithSvc, Bool.false_eq_true, if_false]
    split <;> rfl
  · rfl
  · rfl
  · rw [step_add_reg]
    rfl
  · rw [step_add_imm]
    rfl
  · let flag := (s.readReg64 (.gpr 6)).getLsbD 7 == true
    change VarintPut.ARM64.ambient
      (if flag then s.setPC (s.pc + (-40)) else s.advancePC) = _
    by_cases yes : flag = true
    · rw [if_pos yes]
      exact (show ∀ pc : Word, VarintPut.ARM64.ambient (s.setPC pc) = VarintPut.ARM64.ambient s from fun _ => rfl) _
    · rw [if_neg yes]
      rfl
  · rfl
  · simp only [Program.evalInst, execInstWithSvc, Bool.false_eq_true, if_false]
    split <;> rfl
  · rfl
  · rw [show ((program base).evalInst (.addSubImm .W32 .SUBS .xzr (.gpr 6) 128 false) s) =
        (s.setPState (AddWithCarry32 ((s.readReg64 (.gpr 6)).truncate 32) (~~~(128#32)) true).2).advancePC by
        simp [Program.evalInst, execInstWithSvc, evalAddSub, State.writeReg, State.writeReg64, State.readReg]
        rfl]
    rfl
  · simp only [Program.evalInst, execInstWithSvc, Bool.false_eq_true, if_false]
    split <;> rfl
  · rw [compare_imm]
    rfl
  · simp only [Program.evalInst, execInstWithSvc, Bool.false_eq_true, if_false]
    split <;> rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · have member : (⟨s.readReg64 .x2, 16, true⟩ : Access) ∈
        dataAccesses s (.stp .W64 (.gpr 5) .x3 (.Offset .x2 0)) := by
      simp [dataAccesses, evalAddrMode]
    have write : s.mem.canWrite (s.readReg64 .x2) 8 = true ∧
        s.mem.canWrite (s.readReg64 .x2 + 8) 8 = true := grants _ member
    rw [store_result _ _ write.1 write.2]
    rfl
  · rfl
  · rfl

theorem Run.preserves_ambient {base : Word} {s t : State} {events : List Event}
    (run : Run (program base) s events t) : VarintPut.ARM64.ambient t = VarintPut.ARM64.ambient s := by
  induction run with
  | done => rfl
  | next one _ ih =>
    rw [ih]
    cases one with
    | exec _ _ leaf grants => exact eval_preserves_ambient base _ _ leaf grants


theorem Run.preserves_reg {base : Word} {s t : State} {events : List Event}
    (run : Run (program base) s events t) (reg : Reg) (keep : PreservedReg reg) :
    t.readReg64 reg = s.readReg64 reg := by
  induction run with
  | done => rfl
  | next one _ ih =>
    rw [ih]
    cases one with
    | exec _ _ leaf grants => exact eval_preserves_reg base _ _ leaf grants reg keep

theorem resultMemory_frame (s : State) (input : List UInt8) (address : Word)
    (apart : ∀ index < 16, address ≠ s.readReg64 .x2 + BitVec.ofNat 64 index) :
    ((s.mem.write64 (s.readReg64 .x2) (expectedWords input).1).write64
      (s.readReg64 .x2 + 8) (expectedWords input).2).cells address = s.mem.cells address := by
  let t := (s.writeReg64 (.gpr 5) (expectedWords input).1).writeReg64 .x3 (expectedWords input).2
  exact result_frame t address apart

end Libp2p.VarintGet.ARM64
