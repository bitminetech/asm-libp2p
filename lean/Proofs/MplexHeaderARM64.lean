import Models.MplexHeaderARM64
import Equal.VarintPutARM64
import Proofs.MplexHeader

namespace Libp2p.MplexHeader.ARM64
open Arm64

theorem spill_return (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 18446744073709551584#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 18446744073709551584#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (s.sp + (-32)) (s.readReg64 .x29)).write64
        (s.sp + (-32) + 8) (s.readReg64 .lr))).writeReg64 .sp (s.sp + (-32))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem branch_writer (base : BitVec 64) (s : State) :
    (s.pc = atSite base 3 →
      (program base).evalInst instructions[3]! s =
        (s.writeReg64 .lr (atSite base 4)).setPC (writer base)) ∧
    (s.pc = atSite base 7 →
      (program base).evalInst instructions[7]! s =
        (s.writeReg64 .lr (atSite base 8)).setPC (writer base)) := by
  constructor
  · intro pc
    change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + (-0x65cc)) = _
    rw [pc]
    rw [(call_targets base).1]
    rw [atSite, atSite, BitVec.add_assoc]
    rfl
  · intro pc
    change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + (-0x65dc)) = _
    rw [pc]
    rw [(call_targets base).2]
    rw [atSite, atSite, BitVec.add_assoc]
    rfl

theorem set_frame_pointer (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[1]! s = (s.writeReg64 .x29 s.sp).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  rfl

theorem spill_arguments (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[2]! s =
      (s.setMem ((s.mem.write64 (s.sp + 16#64) (s.readReg64 .x0)).write64
        (s.sp + 16#64 + 8#64) (s.readReg64 .x1))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem restore_arguments (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + 16#64) 8 = true)
    (r1 : s.mem.canRead (s.sp + 16#64 + 8#64) 8 = true) :
    (program base).evalInst instructions[4]! s =
      ((s.writeReg64 .x0 (s.mem.read64 (s.sp + 16#64))).writeReg64 .x1
        (s.mem.read64 (s.sp + 16#64 + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem offset_arguments (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[5]! s =
      (s.writeReg64 .x0 (s.readReg64 .x0 + 8#64)).advancePC ∧
    (program base).evalInst instructions[6]! s =
      (s.writeReg64 .x1 (s.readReg64 .x1 + 24#64)).advancePC := by
  constructor <;> simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  all_goals
    rw [BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.add_comm]

theorem restore_return (base : BitVec 64) (s : State)
    (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true)
    (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    (program base).evalInst instructions[8]! s =
      (((s.writeReg64 .sp (s.sp + 32#64)).writeReg64 .x29 (s.mem.read64 s.sp)).writeReg64 .lr
        (s.mem.read64 (s.sp + 8#64))).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
    State.writeReg]

theorem return_to_caller (base : BitVec 64) (s : State) :
    (program base).evalInst instructions[9]! s = s.setPC (s.readReg64 .lr) := rfl

def enterStack (s : State) : BitVec 64 :=
  s.sp + 18446744073709551584#64

theorem sp_alignment (s : State) : s.spAligned = true ↔ s.sp.toNat % 16 = 0 := by
  simp only [State.spAligned, beq_iff_eq]
  constructor
  · intro h
    have natural := congrArg BitVec.toNat h
    simpa [BitVec.toNat_and, ← Nat.and_two_pow_sub_one_eq_mod (n := 4)] using natural
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.toNat_and, ← Nat.and_two_pow_sub_one_eq_mod (n := 4)] using h

theorem enterStack_aligned (s : State) (aligned : s.sp.toNat % 16 = 0) :
    (enterStack s).toNat % 16 = 0 := by
  rw [enterStack, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (show 16 ∣ 2^64 by decide)]
  change (s.sp.toNat + 18446744073709551584) % 16 = 0
  omega

def prologue (base : BitVec 64) (s : State) : State :=
  ((program base).evalInst instructions[2]!
    ((program base).evalInst instructions[1]!
      ((program base).evalInst instructions[0]! s)))

set_option maxRecDepth 4096 in
theorem prefix_effect (base : BitVec 64) (s : State) (aligned : s.sp.toNat % 16 = 0)
    (w0 : s.mem.canWrite (enterStack s) 8 = true)
    (w1 : s.mem.canWrite (enterStack s + 8#64) 8 = true)
    (w2 : ((s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
      (enterStack s + 8#64) (s.readReg64 .lr)).canWrite (enterStack s + 16#64) 8 = true)
    (w3 : ((s.mem.write64 (enterStack s) (s.readReg64 .x29)).write64
      (enterStack s + 8#64) (s.readReg64 .lr)).canWrite (enterStack s + 16#64 + 8#64) 8 = true) :
    prologue base s =
      let stack := enterStack s
      let savedReturn := (s.mem.write64 stack (s.readReg64 .x29)).write64 (stack + 8#64) (s.readReg64 .lr)
      let savedArgs := (savedReturn.write64 (stack + 16#64) (s.readReg64 .x0)).write64
        (stack + 16#64 + 8#64) (s.readReg64 .x1)
      (((s.setMem savedArgs).writeReg64 .sp stack).writeReg64 .x29 stack).setPC (s.pc + 12#64) := by
  unfold prologue
  rw [spill_return base s ((sp_alignment s).mpr aligned) w0 w1, set_frame_pointer]
  rw [spill_arguments]
  · simp [State.advancePC, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, BitVec.add_assoc, enterStack]
  · apply (sp_alignment _).mpr
    exact enterStack_aligned s aligned
  · simpa [State.readReg64, State.advancePC, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, enterStack, BitVec.add_assoc] using w2
  · simpa [State.readReg64, State.advancePC, State.setPC, State.setMem, State.writeReg64, RegFile.read, RegFile.write, enterStack, BitVec.add_assoc] using w3

namespace Memory

def Agree (m n : Arm64.Memory) (address : BitVec 64) (size : Nat) : Prop :=
  ∀ a, Span address size a → m.cells a = n.cells a

theorem Agree.first {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address (size + 1)) : m.cells address = n.cells address :=
  h address ⟨0, by omega, BitVec.add_zero _ |>.symm⟩

theorem Agree.tail {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address (size + 1)) : Agree m n (address + 1#64) size := by
  intro a member
  exact h a (subspan (offset := 1) (by omega) member)

theorem Agree.read8 {m n : Arm64.Memory} {address : BitVec 64} (h : m.cells address = n.cells address) :
    m.read8 address = n.read8 address := by
  simp only [Arm64.Memory.read8, h]

theorem Agree.allPerm {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) (p : Option Perm → Bool) :
    m.allPerm p address size = n.allPerm p address size := by
  induction size generalizing address with
  | zero => rfl
  | succ size ih => simp only [Arm64.Memory.allPerm, Arm64.Memory.perm,
      h.first, ih h.tail]

theorem Agree.allNoLazyFree {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.allNoLazyFree address size = n.allNoLazyFree address size := by
  induction size generalizing address with
  | zero => rfl
  | succ size ih => simp only [Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree,
      h.first, ih h.tail]

theorem Agree.canRead {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canRead address size = n.canRead address size := by
  simp only [Arm64.Memory.canRead, h.allPerm, h.allNoLazyFree]

theorem Agree.canWrite {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canWrite address size = n.canWrite address size := h.allPerm _

theorem Agree.canExec {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canExec address size = n.canExec address size := h.allPerm _

theorem Agree.atByte {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) (i : Fin size) :
    m.read8 (address + BitVec.ofNat 64 i.val) = n.read8 (address + BitVec.ofNat 64 i.val) :=
  Agree.read8 (h _ ⟨i.val, i.isLt, rfl⟩)

theorem Agree.read32 {m n : Arm64.Memory} {address : BitVec 64} (h : Agree m n address 4) :
    m.read32 address = n.read32 address := by
  have byte (i : Nat) (hi : i < 4) := h.atByte ⟨i, hi⟩
  simp only [Arm64.Memory.read32, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

theorem Agree.read64 {m n : Arm64.Memory} {address : BitVec 64} (h : Agree m n address 8) :
    m.read64 address = n.read64 address := by
  have byte (i : Nat) (hi : i < 8) := h.atByte ⟨i, hi⟩
  simp only [Arm64.Memory.read64, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

theorem write64_outside (m : Arm64.Memory) (p v a : BitVec 64)
    (outside : ¬Span p 8 a) : (m.write64 p v).cells a = m.cells a := by
  have apart (i : Nat) (hi : i < 8) : a ≠ p + BitVec.ofNat 64 i :=
    fun hit => outside ⟨i, hi, hit⟩
  simp only [Arm64.Memory.write64, Arm64.Memory.write8,
    if_neg (apart 0 (by decide)), if_neg (apart 1 (by decide)), if_neg (apart 2 (by decide)),
    if_neg (apart 3 (by decide)), if_neg (apart 4 (by decide)), if_neg (apart 5 (by decide)),
    if_neg (apart 6 (by decide)), if_neg (apart 7 (by decide))]

theorem Agree.write64 {m n : Arm64.Memory} {p q value : BitVec 64} {size : Nat}
    (agree : Agree m n q size) (apart : Disjoint q size p 8) : Agree (m.write64 p value) n q size :=
  fun a member => (write64_outside m p value a (apart a member)).trans (agree a member)

theorem Agree.trans {m n o : Arm64.Memory} {p : BitVec 64} {size : Nat}
    (h : Agree m n p size) (k : Agree n o p size) : Agree m o p size :=
  fun a span => (h a span).trans (k a span)

theorem Agree.subspan {m n : Arm64.Memory} {p : BitVec 64} {extent offset size : Nat}
    (h : Agree m n p extent) (fits : offset + size ≤ extent) :
    Agree m n (p + BitVec.ofNat 64 offset) size :=
  fun a member => h a (MplexHeader.subspan fits member)

theorem Agree.loaded {m n : Arm64.Memory} {base : BitVec 64}
    (agree : Agree m n base 40) (source : loaded base n) : loaded base m := by
  intro site
  obtain ⟨aligned, exec, word⟩ := source site
  have state := agree.subspan (offset := 4 * site.val) (size := 4) (by omega)
  exact ⟨aligned, state.canExec.trans exec, state.read32.trans word⟩

theorem Agree.writerImage {m n : Arm64.Memory} {base : BitVec 64}
    (agree : Agree m n base 60) (source : VarintPut.ARM64.HasImage base n) :
    VarintPut.ARM64.HasImage base m := by
  intro site
  obtain ⟨aligned, exec, word⟩ := source site
  have siteBound : site.val < 15 := site.isLt
  have state := agree.subspan (offset := 4 * site.val) (size := 4) (by omega)
  exact ⟨aligned, state.canExec.trans exec, state.read32.trans word⟩

end Memory

namespace Writer
open Libp2p.VarintPut.ARM64

/-- The whole-buffer borrowing contract entails each writer's two subloans. -/
structure Loan (m : Arm64.Memory) (input output : BitVec 64) : Prop where
  readable : m.canRead input 8 = true
  writeFirst : m.canWrite (output + 8#64) 8 = true
  writeSecond : m.canWrite (output + 8#64 + 8#64) 8 = true
  byteWritable : ∀ i, i ≤ 9 → m.canWrite (output + 8#64 + BitVec.ofNat 64 i) 1 = true
  lengthWritable : m.canWrite output 8 = true
  inputAligned : input.toNat % 8 = 0
  outputAligned : output.toNat % 8 = 0
  inputExtent : input.toNat + 8 ≤ 2^64
  outputExtent : output.toNat + 24 ≤ 2^64
  separate : Disjoint input 8 output 24

theorem Loan.agree {m n : Arm64.Memory} {input output : BitVec 64} (loan : Loan m input output)
    (inputAgree : Memory.Agree n m input 8) (outputAgree : Memory.Agree n m output 24) :
    Loan n input output := by
  refine ⟨inputAgree.canRead.trans loan.readable, ?_, ?_, ?_, ?_, loan.inputAligned,
    loan.outputAligned, loan.inputExtent, loan.outputExtent, loan.separate⟩
  · exact (Memory.Agree.canWrite (fun a h => outputAgree a (subspan (offset := 8) (by decide) h))).trans loan.writeFirst
  · have h : Memory.Agree n m (output + 8#64 + 8#64) 8 := by
      rw [BitVec.add_assoc]
      exact fun a h => outputAgree a (subspan (offset := 16) (by decide) h)
    exact h.canWrite.trans loan.writeSecond
  · intro i hi
    have h : Memory.Agree n m (output + 8#64 + BitVec.ofNat 64 i) 1 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact fun a h => outputAgree a (subspan (offset := 8 + i) (by omega) h)
    exact h.canWrite.trans (loan.byteWritable i hi)
  · have h : Memory.Agree n m output 8 :=
      fun a ⟨i, hi, eq⟩ => outputAgree a ⟨i, by omega, eq⟩
    exact h.canWrite.trans loan.lengthWritable

theorem Loan.entry {s : State} {base : BitVec 64}
    (loan : Loan s.mem (s.readReg64 .x0) (s.readReg64 .x1))
    (loaded : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (spAligned : s.sp.toNat % 16 = 0) (retAligned : (s.readReg64 .lr).toNat % 4 = 0)
    (retOutside : ¬Span base 60 (s.readReg64 .lr)) (codeExtent : base.toNat + 60 ≤ 2^64)
    (codeSeparate : Disjoint (s.readReg64 .x1) 24 base 60) : Entry base s := by
  refine ⟨loaded, running, pc, loan.readable, loan.writeFirst, loan.writeSecond,
    loan.byteWritable, ?_, loan.inputAligned, loan.outputAligned, spAligned, retAligned, retOutside,
    loan.inputExtent, loan.outputExtent, codeExtent, loan.separate, ?_⟩
  · simpa only [BitVec.add_zero] using loan.lengthWritable
  · intro i hi j hj eq
    exact codeSeparate _ ⟨i, hi, rfl⟩ ⟨j, hj, eq⟩

/-- All projections refer to the same retirement run. -/
theorem call (base : BitVec 64) (s : State) (entry : Entry base s) :
    ∃ final, Run base s final ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧ final.vregs = s.vregs ∧
      (∀ r, Reg.x0 ≠ r → Reg.x2 ≠ r → Reg.x3 ≠ r → final.readReg64 r = s.readReg64 r) ∧
      final.readReg64 .x0 = 0 ∧ Output s final.mem ∧
      TraceFootprint base (fun a => InBuffer (s.readReg64 .x0) 8 a ∨ InBuffer (s.readReg64 .x1) 24 a)
        (trace base s) ∧
      (∀ a, ¬ InBuffer (s.readReg64 .x1) 24 a → final.mem.cells a = s.mem.cells a) ∧
      (trace base s).length ≤ 65 ∧ ambient final = ambient s := by
  obtain ⟨abi, run, sp, pc, status, vectors, regs⟩ := equal.abi base s entry
  obtain ⟨out, outRun, zero, result⟩ := equal.reference base s entry
  obtain ⟨mem, memRun, traceSafe, _, frame⟩ := equal.memorySafety base s entry
  obtain ⟨_, _, bound, _, _, _, _⟩ := equal.termination base s entry
  obtain ⟨eff, effRun, effects⟩ := equal.effects base s entry
  have same (t : State) (h : Run base s t) : t = abi := h.toRuns.deterministic run.toRuns
  have outEq := same out outRun
  have memEq := same mem memRun
  have effEq := same eff effRun
  subst out
  subst mem
  subst eff
  exact ⟨abi, run, pc, sp, status, vectors, regs, zero, result, traceSafe, frame, bound, effects⟩

end Writer
end Libp2p.MplexHeader.ARM64
