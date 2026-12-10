import Models.PBSizeARM64Execution
import Proofs.PBSize
import Proofs.VarintLengthARM64

namespace Libp2p.PBSize.ARM64

open Arm64
open Libp2p.VarintLength (lengthAux lengthAux_pos reference_eq_lengthAux)

theorem Run.trans {p : Program} {base : BitVec 64} {a b c : State} {xs ys : List (Fin 23)}
    (ab : Run p base xs a b) (bc : Run p base ys b c) : Run p base (xs ++ ys) a c := by
  induction ab with
  | refl => exact bc
  | step one _ ih => exact .step one (ih bc)

theorem Run.first_return {p : Program} {base stop : BitVec 64} {s final : State} {trace}
    (steps : Run p base trace s final)
    (outside : ∀ i : Fin 23, stop ≠ base + BitVec.ofNat 64 (4 * i.val)) :
    StepsUntil p (fun t => t.pc = stop) s final := by
  induction steps with
  | refl => exact .refl _
  | @step index _ _ _ _ one _ ih =>
    cases one with
    | exec pc running fetched =>
      exact .step (by simpa [pc] using Ne.symm (outside index)) (.exec running fetched) ih

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : ImageLoaded base memory) (i : Fin 23) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decode
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word,
    ne_eq, not_true_eq_false]
  rw [getElem!_pos words i.val i.isLt]
  exact decodes

theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (i : Fin 23) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    StepAt (program base) base i s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply StepAt.exec pc running
  rw [pc]
  exact fetch_instruction loaded i

def compare (s : State) (r : Reg) : State :=
  (s.setPState (Libp2p.VarintLength.ARM64.compareFlags (s.readReg64 r) 128)).advancePC

def increment (s : State) : State :=
  (s.writeReg64 .x6 (s.readReg64 .x6 + 1)).advancePC

def reduce (s : State) (r : Reg) : State :=
  let shifted := (s.writeReg64 r (s.readReg64 r >>> 7)).advancePC
  increment shifted

theorem eval_increment (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x6 .x6 1 false) s = increment s := by
  change (s.writeReg64 .x6 (evalAddSub .W64 .ADD (s.readReg64 .x6) 1 none).1).advancePC = _
  have add_exact (a b : BitVec 64) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
    change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
  rw [add_exact]
  rfl

theorem eval_branch (base : BitVec 64) (s : State) (r : Reg) :
    (program base).evalInst (.bCond .CC 16) (compare s r) =
      if (s.readReg64 r).toNat < 128 then (compare s r).setPC (s.pc + 20)
      else (compare s r).advancePC := by
  change (Libp2p.VarintLength.ARM64.program base).evalInst _ _ = _
  rw [Libp2p.VarintLength.ARM64.branch_effect _ _ (s.readReg64 r)]
  · simp [compare, State.advancePC, State.setPState, BitVec.add_assoc] <;> rfl
  · rfl

def loopNext (s : State) (r : Reg) : State :=
  (reduce (compare s r).advancePC r).setPC s.pc

def loopDone (s : State) (r : Reg) : State :=
  (compare s r).setPC (s.pc + 20)

theorem loopNext_count (s : State) (r : Reg) (cursor : r = .x3 ∨ r = .x5) :
    (loopNext s r).readReg64 .x6 = s.readReg64 .x6 + 1 := by
  rcases cursor with rfl | rfl <;>
    simp [loopNext, reduce, increment, compare, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write]

theorem loopNext_cursor (s : State) (r : Reg) (cursor : r = .x3 ∨ r = .x5) :
    ((loopNext s r).readReg64 r).toNat = (s.readReg64 r).toNat / 128 := by
  rcases cursor with rfl | rfl <;>
    simp [loopNext, reduce, increment, compare, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, State.setPState,
      RegFile.read, RegFile.write, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

def cursor (first : Bool) : Reg := if first then .x3 else .x5

def loopOffset (first : Bool) : BitVec 64 := if first then 24 else 44

theorem loop_iteration {base : BitVec 64} {s : State} (first : Bool)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + loopOffset first)
    (more : 128 ≤ (s.readReg64 (cursor first)).toNat) :
    Run (program base) base [loopSite first 0, loopSite first 1, loopSite first 2, loopSite first 3, loopSite first 4] s (loopNext s (cursor first)) := by
  let r := cursor first
  let a := compare s r
  let b := a.advancePC
  let c := (b.writeReg64 r (b.readReg64 r >>> 7)).advancePC
  let d := increment c
  have evalCompare : (program base).evalInst (instructions[(loopSite first 0).val]'(loopSite first 0).isLt) s = a := by
    cases first <;> rfl
  have evalBranch : (program base).evalInst (instructions[(loopSite first 1).val]'(loopSite first 1).isLt) a = b := by
    have branch := eval_branch base s r
    rw [if_neg (Nat.not_lt.mpr more)] at branch
    cases first <;> exact branch
  have evalShift : (program base).evalInst (instructions[(loopSite first 2).val]'(loopSite first 2).isLt) b = c := by
    cases first <;> rfl
  have evalCount : (program base).evalInst (instructions[(loopSite first 3).val]'(loopSite first 3).isLt) c = d := by
    cases first <;> exact eval_increment base c
  have evalBack : (program base).evalInst (instructions[(loopSite first 4).val]'(loopSite first 4).isLt) d =
      loopNext s r := by
    have same : d.pc + 0xfffffffffffffff0 = s.pc := by
      simp [d, c, b, a, increment, compare, State.advancePC, State.writeReg64,
        State.setPState, BitVec.add_assoc] <;> rfl
    cases first <;> (change d.setPC (d.pc + 0xfffffffffffffff0) = d.setPC s.pc; rw [same])
  have one : StepAt (program base) base (loopSite first 0) s a := by
    rw [← evalCompare]
    exact step_instruction loaded running (loopSite first 0) (by cases first <;> exact pc)
  have two : StepAt (program base) base (loopSite first 1) a b := by
    rw [← evalBranch]
    apply step_instruction (s := a) loaded running
    cases first <;> simp [a, compare, State.advancePC, State.setPState, pc, loopOffset,
      loopSite, BitVec.add_assoc] <;> rfl
  have three : StepAt (program base) base (loopSite first 2) b c := by
    rw [← evalShift]
    apply step_instruction (s := b) loaded running
    cases first <;> simp [b, a, compare, State.advancePC, State.setPState, pc, loopOffset,
      loopSite, BitVec.add_assoc] <;> rfl
  have four : StepAt (program base) base (loopSite first 3) c d := by
    rw [← evalCount]
    apply step_instruction
    · cases first <;> exact loaded
    · cases first <;> exact running
    · cases first <;> simp [c, b, a, compare, State.advancePC, State.writeReg64, State.setPState, pc,
        loopOffset, loopSite, BitVec.add_assoc] <;> rfl
  have five : StepAt (program base) base (loopSite first 4) d (loopNext s r) := by
    rw [← evalBack]
    apply step_instruction
    · cases first <;> exact loaded
    · cases first <;> exact running
    · cases first <;> simp [d, c, b, a, increment, compare, State.advancePC, State.writeReg64,
        State.setPState, pc, loopOffset, loopSite, BitVec.add_assoc] <;> rfl
  exact .step one (.step two (.step three (.step four (.step five (.refl _)))))

theorem loop_exit {base : BitVec 64} {s : State} (first : Bool)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + loopOffset first) (done : (s.readReg64 (cursor first)).toNat < 128) :
    Run (program base) base [loopSite first 0, loopSite first 1] s (loopDone s (cursor first)) := by
  let r := cursor first
  let a := compare s r
  have one : StepAt (program base) base (loopSite first 0) s a := by
    have step := step_instruction loaded running (loopSite first 0) (by cases first <;> exact pc)
    cases first <;> exact step
  have two : StepAt (program base) base (loopSite first 1) a (loopDone s r) := by
    have step := step_instruction (s := a) loaded running (loopSite first 1)
      (by cases first <;> simp [a, compare, State.advancePC, State.setPState, pc,
        loopOffset, loopSite, BitVec.add_assoc] <;> rfl)
    have branch := eval_branch base s r
    rw [if_pos done] at branch
    change StepAt (program base) base (loopSite first 1) a ((compare s r).setPC (s.pc + 20))
    rw [← branch]
    cases first <;> exact step
  exact .step one (.step two (.refl _))

theorem cursor_cases (first : Bool) : cursor first = .x3 ∨ cursor first = .x5 := by
  cases first <;> simp [cursor]

def savedDuringLoop (initial final : State) (r : Reg) : Prop :=
  final.mem = initial.mem ∧ final.status = initial.status ∧ final.sp = initial.sp ∧
  ∀ i : BitVec 5, Reg.gpr i ≠ r → i ≠ 6 →
    final.readReg64 (.gpr i) = initial.readReg64 (.gpr i)

theorem loopNext_frame (s : State) (first : Bool) :
    savedDuringLoop s (loopNext s (cursor first)) (cursor first) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases first <;> rfl
  · cases first <;> rfl
  · cases first <;> rfl
  · intro i hi hx
    cases first <;>
      simp_all [cursor, loopNext, reduce, increment, compare, State.readReg64,
        State.writeReg64, State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write]

theorem loopDone_frame (s : State) (first : Bool) :
    savedDuringLoop s (loopDone s (cursor first)) (cursor first) := by
  exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem savedDuringLoop.trans {a b c : State} {r : Reg}
    (ab : savedDuringLoop a b r) (bc : savedDuringLoop b c r) : savedDuringLoop a c r :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1, bc.2.2.1.trans ab.2.2.1,
    fun i hi hx => (bc.2.2.2 i hi hx).trans (ab.2.2.2 i hi hx)⟩

theorem loopPath_length (first : Bool) (n : Nat) : (loopPath first n).length = 5*n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loopPath, List.replicate_succ, Nat.mul_add] at *; omega

theorem run_loop {base : BitVec 64} {s : State} (first : Bool) (fuel : Nat)
    (positive : 0 < fuel) (bound : (s.readReg64 (cursor first)).toNat < 128 ^ fuel)
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + loopOffset first) :
    ∃ final, Run (program base) base (loopPath first (lengthAux (s.readReg64 (cursor first)).toNat fuel - 1)) s final ∧
      savedDuringLoop s final (cursor first) ∧ final.pc = s.pc + 20 ∧
      final.readReg64 .x6 =
        s.readReg64 .x6 + BitVec.ofNat 64 (lengthAux (s.readReg64 (cursor first)).toNat fuel - 1) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    by_cases done : (s.readReg64 (cursor first)).toNat < 128
    · refine ⟨loopDone s (cursor first), ?_, loopDone_frame s first, rfl, ?_⟩
      · simpa [lengthAux, done, loopPath] using loop_exit first loaded running pc done
      ·
        rw [lengthAux, if_pos done]
        simp [loopDone, compare, State.readReg64, State.advancePC, State.setPState, State.setPC]
    · let next := loopNext s (cursor first)
      have frame := loopNext_frame s first
      have reduced := loopNext_cursor s (cursor first) (cursor_cases first)
      have positive' : 0 < fuel := by
        cases fuel with
        | zero => simp at bound; omega
        | succ n => omega
      have bound' : (next.readReg64 (cursor first)).toNat < 128 ^ fuel := by
        change ((loopNext s (cursor first)).readReg64 (cursor first)).toNat < _
        rw [reduced]
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).2
        simpa [Nat.pow_succ] using bound
      obtain ⟨final, steps, saved, endPC, bytes⟩ :=
        ih (s := next) positive' bound' (frame.1 ▸ loaded) (frame.2.1 ▸ running) pc
      have nonzero := lengthAux_pos fuel ((s.readReg64 (cursor first)).toNat / 128) positive'
      have pathCount : lengthAux (s.readReg64 (cursor first)).toNat (fuel + 1) - 1 =
          (lengthAux ((loopNext s (cursor first)).readReg64 (cursor first)).toNat fuel - 1) + 1 := by
        rw [lengthAux, if_neg done, reduced]
        omega
      refine ⟨final, ?_, frame.trans saved, endPC, ?_⟩
      · rw [pathCount]
        simpa [loopPath, List.replicate_succ, List.append_assoc] using
          (loop_iteration first loaded running pc (Nat.le_of_not_lt done)).trans steps
      ·
        have increased := loopNext_count s (cursor first) (cursor_cases first)
        rw [bytes]
        change (loopNext s (cursor first)).readReg64 .x6 + BitVec.ofNat 64
          (lengthAux ((loopNext s (cursor first)).readReg64 (cursor first)).toNat fuel - 1) = _
        rw [increased, reduced]
        simp only [lengthAux, done, if_false]
        have arith : 1 + lengthAux ((s.readReg64 (cursor first)).toNat / 128) fuel - 1 =
            1 + (lengthAux ((s.readReg64 (cursor first)).toNat / 128) fuel - 1) := by omega
        rw [arith, BitVec.ofNat_add]
        simp [BitVec.add_assoc]

def entry (s : State) : State :=
  let field := s.mem.read64 (s.readReg64 .x0)
  let length := s.mem.read64 (s.readReg64 .x1)
  let a := (s.writeReg64 .x3 field).advancePC
  let b := (a.writeReg64 .x4 length).advancePC
  let c := (b.writeReg64 .x3 (field <<< 3)).advancePC
  let d := (c.writeReg64 .x3 ((field <<< 3) ||| 2)).advancePC
  let e := (d.writeReg64 .x5 length).advancePC
  (e.writeReg64 .x6 2).advancePC

theorem entry_steps {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (hField : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (hLength : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    Run (program base) base [0, 1, 2, 3, 4, 5] s (entry s) := by
  let field := s.mem.read64 (s.readReg64 .x0)
  let length := s.mem.read64 (s.readReg64 .x1)
  let a := (s.writeReg64 .x3 field).advancePC
  let b := (a.writeReg64 .x4 length).advancePC
  let c := (b.writeReg64 .x3 (field <<< 3)).advancePC
  let d := (c.writeReg64 .x3 ((field <<< 3) ||| 2)).advancePC
  let e := (d.writeReg64 .x5 length).advancePC
  have evalA : (program base).evalInst (instructions[0]'(by decide)) s = a := by
    change (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then _ else _) = _
    simp [a, field, hField, Memory.readSized, State.writeReg]
  have evalB : (program base).evalInst (instructions[1]'(by decide)) a = b := by
    change (if !a.mem.canRead (a.readReg64 .x1 + 0) 8 then _ else _) = _
    have same : a.readReg64 .x1 = s.readReg64 .x1 := by rfl
    have mem : a.mem = s.mem := rfl
    simp [b, length, hLength, same, mem, Memory.readSized, State.writeReg]
  have evalC : (program base).evalInst (instructions[2]'(by decide)) b = c := by
    rfl
  have evalD : (program base).evalInst (instructions[3]'(by decide)) c = d := by
    rfl
  have evalE : (program base).evalInst (instructions[4]'(by decide)) d = e := by
    change (d.writeReg64 .x5 (0 ||| (d.readReg64 .x4 <<< 0))).advancePC = e
    have same : d.readReg64 .x4 = length := rfl
    simp [same, e]
  have evalF : (program base).evalInst (instructions[5]'(by decide)) e = entry s := rfl
  have one : StepAt (program base) base 0 s a := by
    rw [← evalA]
    exact step_instruction loaded running 0 (by simpa using pc)
  have two : StepAt (program base) base 1 a b := by
    rw [← evalB]
    exact step_instruction (s := a) loaded running 1 (by simp [a, State.advancePC, State.writeReg64, pc])
  have three : StepAt (program base) base 2 b c := by
    rw [← evalC]
    exact step_instruction (s := b) loaded running 2
      (by simp [b, a, State.advancePC, State.writeReg64, pc, BitVec.add_assoc] <;> rfl)
  have four : StepAt (program base) base 3 c d := by
    rw [← evalD]
    exact step_instruction (s := c) loaded running 3
      (by simp [c, b, a, State.advancePC, State.writeReg64, pc, BitVec.add_assoc] <;> rfl)
  have five : StepAt (program base) base 4 d e := by
    rw [← evalE]
    exact step_instruction (s := d) loaded running 4
      (by simp [d, c, b, a, State.advancePC, State.writeReg64, pc, BitVec.add_assoc] <;> rfl)
  have six : StepAt (program base) base 5 e (entry s) := by
    rw [← evalF]
    exact step_instruction (s := e) loaded running 5
      (by simp [e, d, c, b, a, State.advancePC, State.writeReg64, pc, BitVec.add_assoc] <;> rfl)
  exact .step one (.step two (.step three (.step four (.step five (.step six (.refl _))))))

theorem add_carry (a b : BitVec 64) :
    (AddWithCarry64 a b false).2.c = decide (2^64 ≤ a.toNat + b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).msb = _
  rw [BitVec.zero_add, BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega : b.toNat < 2^65),
    Nat.mod_eq_of_lt (by omega : a.toNat < 2^65),
    Nat.mod_eq_of_lt (by omega : b.toNat + a.toNat < 2^65), Nat.add_comm b.toNat a.toNat]

theorem add_word (a b : BitVec 64) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

abbrev overflow (s : State) : Prop :=
  2^64 ≤ (s.readReg64 .x4).toNat + (s.readReg64 .x6).toNat

def addSize (s : State) : State :=
  let length := s.readReg64 .x4
  let overhead := s.readReg64 .x6
  ((s.writeReg64 .x4 (length + overhead)).setPState (AddWithCarry64 length overhead false).2).advancePC

def finish (s : State) : State :=
  let added := addSize s
  let out := s.readReg64 .x2
  let word := s.readReg64 .x4 + s.readReg64 .x6
  let next := if overflow s then added.writeReg64 .x0 5
              else (added.setMem (s.mem.write64 out word)).writeReg64 .x0 0
  next.setPC (s.readReg64 .lr)

theorem finish_steps {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 64) (writable : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (kept : ImageLoaded base (s.mem.write64 (s.readReg64 .x2)
      (s.readReg64 .x4 + s.readReg64 .x6))) :
    Run (program base) base (finishPath (decide (overflow s))) s (finish s) := by
  let a := addSize s
  have evalA : (program base).evalInst (instructions[16]'(by decide)) s = a := by
    let length := s.readReg64 .x4
    let overhead := s.readReg64 .x6
    change (((s.writeReg64 .x4 (AddWithCarry64 length (overhead <<< 0) false).1).setPState
      (AddWithCarry64 length (overhead <<< 0) false).2).advancePC) = a
    simp [a, addSize, length, overhead, add_word]
  have one : StepAt (program base) base 16 s a := by
    rw [← evalA]
    exact step_instruction loaded running 16 pc
  have nextSite : a.pc = base + BitVec.ofNat 64 (4 * (17 : Fin 23).val) := by
    simp [a, addSize, State.advancePC, State.writeReg64, State.setPState, pc, BitVec.add_assoc] <;> rfl
  have two : StepAt (program base) base 17 a ((program base).evalInst (instructions[17]'(by decide)) a) :=
    step_instruction (s := a) loaded running 17 nextSite
  have branch : a.pstate.c = decide (overflow s) := add_carry _ _
  by_cases over : overflow s
  · let b := a.setPC (a.pc + 16)
    let c := (b.writeReg64 .x0 5).advancePC
    have taken : (program base).evalInst (instructions[17]'(by decide)) a = b := by
      change (if a.pstate.c then b else a.advancePC) = b
      simp [branch, over]
    rw [taken] at two
    have three := step_instruction (s := b) loaded running 21
      (by simp [b, nextSite, State.setPC, BitVec.add_assoc] <;> rfl)
    have four := step_instruction (s := c) loaded running 22
      (by simp [c, b, nextSite, State.advancePC, State.writeReg64, State.setPC, BitVec.add_assoc] <;> rfl)
    have done : (program base).evalInst (instructions[22]'(by decide)) c = finish s := by
      simp [finish, over]
      rfl
    change StepAt (program base) base 22 c ((program base).evalInst (instructions[22]'(by decide)) c) at four
    rw [done] at four
    rw [decide_eq_true over]
    exact .step one (.step two (.step three (.step four (.refl _))))
  · let b := a.advancePC
    let c := (b.setMem (s.mem.write64 (s.readReg64 .x2) (s.readReg64 .x4 + s.readReg64 .x6))).advancePC
    let d := (c.writeReg64 .x0 0).advancePC
    have notTaken : (program base).evalInst (instructions[17]'(by decide)) a = b := by
      change (if a.pstate.c then a.setPC (a.pc + 16) else b) = b
      simp [branch, over]
    rw [notTaken] at two
    have three := step_instruction (s := b) loaded running 18
      (by simp [b, nextSite, State.advancePC, BitVec.add_assoc] <;> rfl)
    have write : (program base).evalInst (instructions[18]'(by decide)) b = c := by
      change (if !b.mem.canWrite (b.readReg64 .x2 + 0) 8 then _ else _) = _
      have addr : b.readReg64 .x2 = s.readReg64 .x2 := rfl
      have value : b.readReg64 .x4 = s.readReg64 .x4 + s.readReg64 .x6 := rfl
      have mem : b.mem = s.mem := rfl
      simp [addr, value, mem, writable, c, Memory.writeSized]
    change StepAt (program base) base 18 b ((program base).evalInst (instructions[18]'(by decide)) b) at three
    rw [write] at three
    have four := step_instruction (s := c) kept running 19
      (by simp [c, b, nextSite, State.advancePC, State.setMem, BitVec.add_assoc] <;> rfl)
    have five := step_instruction (s := d) kept running 20
      (by simp [d, c, b, nextSite, State.advancePC, State.setMem, State.writeReg64, BitVec.add_assoc] <;> rfl)
    have done : (program base).evalInst (instructions[20]'(by decide)) d = finish s := by
      simp [finish, over]
      rfl
    change StepAt (program base) base 20 d ((program base).evalInst (instructions[20]'(by decide)) d) at five
    rw [done] at five
    rw [decide_eq_false over]
    exact .step one (.step two (.step three (.step four (.step five (.refl _)))))

theorem callPath_bound (field length : UInt64) : (callPath field length).length ≤ 105 := by
  have count := overhead_bound field length
  have k := VarintLength.reference_pos (key field)
  have l := VarintLength.reference_pos length
  simp only [callPath, List.length_append, List.length_cons, List.length_nil, loopPath_length]
  have finish : (finishPath (decide (2^64 ≤ size field length))).length ≤ 5 := by
    unfold finishPath
    split <;> decide
  omega

set_option maxHeartbeats 2000000 in
theorem invocation {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (hField : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (hLength : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (hOut : s.mem.canWrite (s.readReg64 .x2) 8 = true)
    (codeKept : ∀ word, ImageLoaded base (s.mem.write64 (s.readReg64 .x2) word)) :
    let field := UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat
    let length := UInt64.ofNat (s.mem.read64 (s.readReg64 .x1)).toNat
    ∃ final, Run (program base) base (callPath field length) s final ∧
      final.pc = s.readReg64 .lr ∧ final.status = s.status ∧ final.sp = s.sp ∧
      match result field length with
      | none => final.readReg64 .x0 = 5 ∧ final.mem = s.mem
      | some word => final.readReg64 .x0 = 0 ∧ final.mem = s.mem.write64 (s.readReg64 .x2) word.toBitVec := by
  let entryState := entry s
  let field := UInt64.ofNat (s.mem.read64 (s.readReg64 .x0)).toNat
  let length := UInt64.ofNat (s.mem.read64 (s.readReg64 .x1)).toNat
  let firstLen := VarintLength.reference (key field)
  let secondLen := VarintLength.reference length
  have atKey : entryState.pc = base + loopOffset true := by
    simp [entryState, entry, State.advancePC, State.writeReg64, pc, loopOffset, BitVec.add_assoc] <;> rfl
  have bound (x : BitVec 64) : x.toNat < 128^10 := by have := x.isLt; omega
  obtain ⟨a, firstSteps, firstSaved, atLength, firstCount⟩ :=
    run_loop (s := entryState) true 10 (by decide) (bound _) loaded running atKey
  have atLength' : a.pc = base + loopOffset false := by
    rw [atLength, atKey]
    simp [loopOffset, BitVec.add_assoc] <;> rfl
  obtain ⟨b, secondSteps, secondSaved, atFinish, secondCount⟩ :=
    run_loop false 10 (by decide) (bound _) (firstSaved.1 ▸ loaded) (firstSaved.2.1 ▸ running) atLength'
  have atFinish' : b.pc = base + 64 := by
    rw [atFinish, atLength']
    simp [loopOffset, BitVec.add_assoc] <;> rfl
  have memory : b.mem = s.mem := secondSaved.1.trans firstSaved.1
  have state : b.status = s.status := secondSaved.2.1.trans firstSaved.2.1
  have stack : b.sp = s.sp := secondSaved.2.2.1.trans firstSaved.2.2.1
  have unchanged (i : BitVec 5) (keyReg : Reg.gpr i ≠ cursor true)
      (lenReg : Reg.gpr i ≠ cursor false) (countReg : i ≠ 6) :
      b.readReg64 (.gpr i) = entryState.readReg64 (.gpr i) :=
    (secondSaved.2.2.2 i lenReg countReg).trans (firstSaved.2.2.2 i keyReg countReg)
  have out : b.readReg64 .x2 = s.readReg64 .x2 := unchanged 2 (by decide) (by decide) (by decide)
  have link : b.readReg64 .lr = s.readReg64 .lr := unchanged 30 (by decide) (by decide) (by decide)
  have lengthWord : length.toBitVec = s.mem.read64 (s.readReg64 .x1) := by
    change BitVec.ofNat 64 (s.mem.read64 (s.readReg64 .x1)).toNat = _
    simp
  have fullLength : b.readReg64 .x4 = length.toBitVec := by
    rw [lengthWord]
    exact unchanged 4 (by decide) (by decide) (by decide)
  have lengthCursor : a.readReg64 (cursor false) = length.toBitVec := by
    rw [lengthWord]
    exact firstSaved.2.2.2 5 (by decide) (by decide)
  have fieldCursor : entryState.readReg64 (cursor true) = (key field).toBitVec := key_word _
  have count : b.readReg64 .x6 = BitVec.ofNat 64 (firstLen + secondLen) := by
    have firstPositive := lengthAux_pos 10 (key field).toNat (by decide)
    have secondPositive := lengthAux_pos 10 length.toNat (by decide)
    have counter := show entryState.readReg64 .x6 = 2 from rfl
    rw [secondCount, firstCount, counter, fieldCursor, lengthCursor]
    change (2#64 + BitVec.ofNat 64 (lengthAux (key field).toNat 10 - 1)) +
      BitVec.ofNat 64 (lengthAux length.toNat 10 - 1) = _
    rw [← show BitVec.ofNat 64 2 = 2#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 1
    simp only [firstLen, secondLen, reference_eq_lengthAux]
    omega
  have finishSteps := finish_steps (memory ▸ loaded) (state ▸ running)
    atFinish' (by simpa [memory, out] using hOut) (by rw [memory, out]; exact codeKept _)
  let startSteps := entry_steps loaded running pc hField hLength
  have packed := pack_output field length (b.readReg64 .x6) count
  have overflowFixed : overflow b ↔ 2^64 ≤ size field length := by
    unfold overflow
    rw [fullLength]
    exact packed.1.trans (by omega)
  have overflowBit : decide (overflow b) = decide (2^64 ≤ size field length) := by
    cases h : decide (2^64 ≤ size field length)
    · exact decide_eq_false (fun over => of_decide_eq_false h (overflowFixed.mp over))
    · exact decide_eq_true (overflowFixed.mpr (of_decide_eq_true h))
  rw [overflowBit] at finishSteps
  rw [fieldCursor] at firstSteps
  rw [lengthCursor] at secondSteps
  refine ⟨finish b, ?_, ?_, ?_, ?_, ?_⟩
  · change Run (program base) base (callPath field length) s (finish b)
    rw [callPath, reference_eq_lengthAux, reference_eq_lengthAux]
    exact ((startSteps.trans firstSteps).trans secondSteps).trans finishSteps
  · by_cases over : overflow b <;> simp [finish, over, State.setPC, link]
  · by_cases over : overflow b <;>
      simp [finish, over, addSize, State.setPC, State.writeReg64, State.setPState, State.setMem,
        State.advancePC, state]
  · by_cases over : overflow b <;>
      simp [finish, over, addSize, State.setPC, State.writeReg64, State.setPState, State.setMem,
        State.advancePC, stack]
  · have overhead := overhead_bound field length
    have countNat : (b.readReg64 .x6).toNat = firstLen + secondLen := by
      rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : firstLen + secondLen < 2^64)]
    have sizeNat : size field length = length.toNat + firstLen + secondLen := by
      rw [size_eq_varint_lengths]
      dsimp [firstLen, secondLen]
      omega
    have overflow_iff : overflow b ↔ ¬size field length < 2^64 := by
      unfold overflow
      rw [fullLength, countNat, sizeNat]
      change (2^64 ≤ length.toNat + (firstLen + secondLen)) ↔ _
      omega
    have word : b.readReg64 .x4 + b.readReg64 .x6 = (UInt64.ofNat (size field length)).toBitVec := by
      rw [fullLength, count, sizeNat]
      have convert : length.toBitVec = BitVec.ofNat 64 length.toNat := by
        change length.toBitVec = BitVec.ofNat 64 length.toBitVec.toNat
        simp
      rw [convert, ← BitVec.ofNat_add, ← Nat.add_assoc]
      rfl
    change match result field length with
      | none => (finish b).readReg64 .x0 = 5 ∧ (finish b).mem = s.mem
      | some word => (finish b).readReg64 .x0 = 0 ∧
          (finish b).mem = s.mem.write64 (s.readReg64 .x2) word.toBitVec
    by_cases over : overflow b
    · have tooBig := overflow_iff.mp over
      rw [result, if_neg tooBig, finish, if_pos over]
      exact ⟨rfl, memory⟩
    · have fits : size field length < 2^64 := Nat.lt_of_not_ge (fun h => over (overflow_iff.mpr (Nat.not_lt.mpr h)))
      rw [result, if_pos fits, finish, if_neg over]
      constructor
      · rfl
      · change b.mem.write64 (b.readReg64 .x2) (b.readReg64 .x4 + b.readReg64 .x6) = _
        rw [memory, out, word]

end Libp2p.PBSize.ARM64
