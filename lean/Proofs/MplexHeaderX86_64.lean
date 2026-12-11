import Models.MplexHeaderX86_64
import Equal.VarintPutX86_64
import Proofs.MplexHeader
import X86.Effects

namespace Libp2p.MplexHeader.X86_64

variable [placement : Placement]
open X86

omit placement in
private theorem and_full (v : Val) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
omit placement in
theorem spill (s : Cpu) (running : s.ms = none) (reg : GPR) (disp : Val) (width : Nat) :
    let after := step ⟨.mov .q (.mem {base := some .rsp, disp}) (.reg reg), width⟩ s
    after.mem = s.mem.writeSize .q (s.regs.rsp + disp) (s.regs.get reg) ∧
    after.regs = s.regs ∧ after.rip = s.rip + BitVec.ofNat 64 width ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
omit placement in
theorem reload (s : Cpu) (running : s.ms = none) (reg : GPR) (disp : Val) (width : Nat) :
    let after := step ⟨.mov .q (.reg reg) (.mem {base := some .rsp, disp}), width⟩ s
    after.regs = s.regs.set reg (s.mem.readSize .q (s.regs.rsp + disp)) ∧
    after.mem = s.mem ∧ after.rip = s.rip + BitVec.ofNat 64 width ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.writeView]

set_option linter.unusedSimpArgs false in
omit placement in
theorem call_effect (s : Cpu) (running : s.ms = none) (disp : Val)
    (target : canonical (s.rip + 5#64 + disp) = true) :
    let after := step ⟨.call (.rel disp), 5⟩ s
    after.rip = s.rip + 5#64 + disp ∧ after.regs = {s.regs with rsp := s.regs.rsp - 8#64} ∧
    after.mem = s.mem.writeSize .q (s.regs.rsp - 8#64) (s.rip + 5#64) ∧
    after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.push, Cpu.setReg, Cpu.writeMem,
    Cpu.setRip, Regs.get, Regs.set, target, Value.writeView, Value.trunc, Size.mask]

set_option linter.unusedSimpArgs false in
omit placement in
theorem add_effect (s : Cpu) (running : s.ms = none) (reg : GPR) (value : Val) :
    let after := step ⟨.bin .add .q (.reg reg) (.imm value), 4⟩ s
    after.regs = s.regs.set reg (s.regs.get reg + value) ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.add, Flags.addResult, Value.writeView, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem sub_stack (s : Cpu) (running : s.ms = none) :
    let after := step instructions[0]! s
    after.regs = {s.regs with rsp := s.regs.rsp - 24#64} ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none := by
  change let after := step ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩ s
    after.regs = {s.regs with rsp := s.regs.rsp - 24#64} ∧
    after.mem = s.mem ∧ after.rip = s.rip + 4#64 ∧ after.ms = none
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, and_full]

theorem spill_input (s : Cpu) (running : s.ms = none) :
    let next := step instructions[1]! s
    next.mem = s.mem.writeSize .q s.regs.rsp s.regs.rdi ∧
      next.regs = s.regs ∧ next.rip = s.rip + 4#64 ∧ next.ms = none := by
  change let next := step ⟨.mov .q (.mem {base := some .rsp, disp := 0}) (.reg .rdi), 4⟩ s
    next.mem = s.mem.writeSize .q s.regs.rsp s.regs.rdi ∧
      next.regs = s.regs ∧ next.rip = s.rip + 4#64 ∧ next.ms = none
  have result := spill s running .rdi 0 4
  refine ⟨?_, result.2⟩
  rw [result.1]
  change s.mem.writeSize .q (s.regs.rsp + 0#64) s.regs.rdi = _
  rw [BitVec.add_zero]

theorem spill_output (s : Cpu) (running : s.ms = none) :
    let next := step instructions[2]! s
    next.mem = s.mem.writeSize .q (s.regs.rsp + 8#64) s.regs.rsi ∧
      next.regs = s.regs ∧ next.rip = s.rip + 5#64 ∧ next.ms = none :=
  spill s running .rsi 8 5

def advance (indices : List Nat) (s : Cpu) : Cpu :=
  indices.foldl (fun current i => step instructions[i]! current) s

def firstCall (s : Cpu) : Cpu := advance [0, 1, 2, 3] s

def privateStack (s : Cpu) : Val := s.regs.rsp - 32#64

set_option maxHeartbeats 400000 in
set_option maxRecDepth 8192 in
theorem first_call_effect (base : Val) (s : Cpu) (atBase : s.rip = base)
    (running : s.ms = none) (target : canonical (writer base) = true) :
    let c := firstCall s
    c.rip = writer base ∧ c.ms = none ∧
      c.regs = {s.regs with rsp := privateStack s} ∧
      c.mem = ((s.mem.writeSize .q (s.regs.rsp - 24#64) s.regs.rdi).writeSize
        .q (s.regs.rsp - 24#64 + 8#64) s.regs.rsi).writeSize
        .q (privateStack s) (base + 18#64) := by
  let a := step instructions[0]! s
  have s0 : a.regs = {s.regs with rsp := s.regs.rsp - 24#64} ∧
      a.mem = s.mem ∧ a.rip = s.rip + 4#64 ∧ a.ms = none := sub_stack s running
  let b := step instructions[1]! a
  have s1' : b.mem = a.mem.writeSize .q a.regs.rsp a.regs.rdi ∧
      b.regs = a.regs ∧ b.rip = a.rip + 4#64 ∧ b.ms = none :=
    spill_input a s0.2.2.2
  let c := step instructions[2]! b
  have s2' : c.mem = b.mem.writeSize .q (b.regs.rsp + 8#64) b.regs.rsi ∧
      c.regs = b.regs ∧ c.rip = b.rip + 5#64 ∧ c.ms = none :=
    spill_output b s1'.2.2.2
  have next : c.rip + 5#64 = base + 18#64 := by
    rw [s2'.2.2.1, s1'.2.2.1, s0.2.2.1, atBase]
    simp only [BitVec.add_assoc]
    rfl
  have calleePC : c.rip + 5#64 + placement.first = writer base := by rw [next]; exact (call_targets base).1
  have targetPC : canonical (c.rip + 5#64 + placement.first) = true := by
    rw [calleePC]
    exact target
  have s3 := call_effect c s2'.2.2.2 placement.first targetPC
  change (step instructions[3]! c).rip = writer base ∧ (step instructions[3]! c).ms = none ∧ _ ∧ _
  refine ⟨s3.1.trans calleePC, s3.2.2.2, ?_, ?_⟩
  · change (step ⟨.call (.rel placement.first), 5⟩ c).regs = _
    rw [s3.2.1, s2'.2.1, s1'.2.1, s0.1]
    simp [privateStack, BitVec.sub_sub]
  · change (step ⟨.call (.rel placement.first), 5⟩ c).mem = _
    rw [s3.2.2.1, s2'.1, s1'.1, s0.2.1, next, s2'.2.1, s1'.2.1, s0.1]
    simp [privateStack, BitVec.sub_sub]

structure Entry (base : Val) (s : Cpu) : Prop where
  wrapperImage : loaded base s.mem
  writerImage : VarintPut.X86_64.ImageLoaded (writer base) s.mem
  running : s.ms = none
  pc : s.rip = base
  target : canonical (writer base) = true
  firstContinuation : canonical (base + 18#64) = true
  secondContinuation : canonical (base + 40#64) = true
  loopTarget : canonical (writer base + 23#64) = true
  exitTarget : canonical (writer base + 50#64) = true
  writerExtent : (writer base).toNat + VarintPut.X86_64.image.length ≤ 2^64
  inputAligned : s.regs.rdi.toNat % 8 = 0
  outputAligned : s.regs.rsi.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  inputExtent : s.regs.rdi.toNat + 16 ≤ 2^64
  outputExtent : s.regs.rsi.toNat + 48 ≤ 2^64
  stackExtent : 32 ≤ s.regs.rsp.toNat
  stackCode : Disjoint (writer base) 68 (privateStack s) 32
  stackWrapper : Disjoint base 45 (privateStack s) 32
  inputStack : Disjoint s.regs.rdi 16 (privateStack s) 40
  outputStack : Disjoint s.regs.rsi 48 (privateStack s) 40
  inputOutput : Disjoint s.regs.rdi 16 s.regs.rsi 48
  outputWriter : Disjoint s.regs.rsi 48 (writer base) 68
  outputWrapper : Disjoint s.regs.rsi 48 base 45
  returnTarget : canonical (s.mem.readSize .q s.regs.rsp) = true
  returnOutside : ¬Span base 45 (s.mem.readSize .q s.regs.rsp) ∧
    ¬Span (writer base) 68 (s.mem.readSize .q s.regs.rsp)

omit placement in
theorem privateStack_nat (s : Cpu) (h : 32 ≤ s.regs.rsp.toNat) :
    (privateStack s).toNat = s.regs.rsp.toNat - 32 := by
  unfold privateStack
  rw [BitVec.toNat_sub_of_le]
  · rfl
  · exact h

omit placement in
theorem stack_offset (s : Cpu) (offset : Val) :
    s.regs.rsp - 24#64 + offset = privateStack s + 8#64 + offset := by
  unfold privateStack
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc s.regs.rsp (-32#64) 8#64, show (-32#64) + 8#64 = -24#64 by decide]

theorem first_call_entry (base : Val) (s : Cpu) (entry : Entry base s) :
    VarintPut.X86_64.Entry (writer base) (firstCall s) := by
  let c := firstCall s
  obtain ⟨pc, running, regs, memory⟩ := first_call_effect base s entry.pc entry.running entry.target
  have out : c.regs.rsi = s.regs.rsi := by change (firstCall s).regs.rsi = _; rw [regs]
  have input : c.regs.rdi = s.regs.rdi := by change (firstCall s).regs.rdi = _; rw [regs]
  have sp : c.regs.rsp = privateStack s := congrArg Regs.rsp regs
  have stackSlot (i : Nat) (hi : i < 8) : Span (privateStack s) 40 (privateStack s + BitVec.ofNat 64 i) :=
    ⟨i, by omega, rfl⟩
  have returnPC : c.mem.readSize .q c.regs.rsp = base + 18#64 := by
    rw [sp, memory]
    exact readSize_writeSize_q _ _ _
  refine ⟨?_, running, pc, entry.loopTarget, entry.exitTarget, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, entry.writerExtent, ?_⟩
  · rw [memory]
    apply VarintPut.X86_64.preserve_image_writeN (n := 8)
    · apply VarintPut.X86_64.preserve_image_writeN (n := 8)
      · apply VarintPut.X86_64.preserve_image_writeN entry.writerImage (n := 8)
        intro i hi j hj h
        have slot : Span (privateStack s) 32 (s.regs.rsp - 24#64 + BitVec.ofNat 64 j) := by
          rw [stack_offset]
          exact subspan (offset := 8) (by decide) ⟨j, hj, rfl⟩
        exact entry.stackCode _ ⟨i, hi, rfl⟩ (h ▸ slot)
      · intro i hi j hj h
        have slot : Span (privateStack s) 32 (s.regs.rsp - 24#64 + 8#64 + BitVec.ofNat 64 j) := by
          rw [stack_offset s 8#64, BitVec.add_assoc (privateStack s) 8#64 8#64,
            show 8#64 + 8#64 = 16#64 by decide]
          exact subspan (offset := 16) (by decide) ⟨j, hj, rfl⟩
        exact entry.stackCode _ ⟨i, hi, rfl⟩ (h ▸ slot)
    · intro i hi j hj h
      exact entry.stackCode _ ⟨i, hi, rfl⟩ ⟨j, by omega, h⟩
  · rw [returnPC]
    exact entry.firstContinuation
  · rw [returnPC, relative_continuation]
    exact placement.firstReturnOutside
  · rw [out]
    intro i hi j hj eq
    exact entry.outputWriter _ ⟨j, by omega, eq⟩ ⟨i, hi, rfl⟩
  · rw [sp, out]
    intro i hi j hj eq
    exact entry.outputStack _ ⟨j, by omega, eq⟩ (stackSlot i hi)
  · rw [input]
    exact entry.inputAligned
  · rw [out]
    exact entry.outputAligned
  · rw [sp, privateStack_nat s entry.stackExtent]
    have h := entry.stackAligned
    have h32 := entry.stackExtent
    omega
  · rw [input]
    have bound := entry.inputExtent
    omega
  · rw [out]
    have bound := entry.outputExtent
    omega
  · rw [sp, privateStack_nat s entry.stackExtent]
    have le := BitVec.isLt s.regs.rsp
    omega
  · rw [input, out]
    intro addr ⟨i, hi, eqi⟩ ⟨j, hj, eqj⟩
    exact entry.inputOutput addr ⟨i, by omega, eqi⟩ ⟨j, by omega, eqj⟩

def secondCall (f : Cpu) : Cpu := advance [4, 5, 6, 7, 8] f

theorem reload_input (s : Cpu) (running : s.ms = none) :
    let next := step instructions[4]! s
    next.regs = {s.regs with rdi := s.mem.readSize .q s.regs.rsp} ∧
      next.mem = s.mem ∧ next.rip = s.rip + 4#64 ∧ next.ms = none := by
  change let next := step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 0}), 4⟩ s
    next.regs = {s.regs with rdi := s.mem.readSize .q s.regs.rsp} ∧
      next.mem = s.mem ∧ next.rip = s.rip + 4#64 ∧ next.ms = none
  have r := reload s running .rdi 0 4
  refine ⟨?_, r.2⟩
  rw [r.1]
  change s.regs.set .rdi (s.mem.readSize .q (s.regs.rsp + 0#64)) = _
  rw [BitVec.add_zero]
  rfl

theorem reload_output (s : Cpu) (running : s.ms = none) :
    let next := step instructions[5]! s
    next.regs = {s.regs with rsi := s.mem.readSize .q (s.regs.rsp + 8#64)} ∧
      next.mem = s.mem ∧ next.rip = s.rip + 5#64 ∧ next.ms = none :=
  reload s running .rsi 8 5

theorem advance_input (s : Cpu) (running : s.ms = none) :
    let next := step instructions[6]! s
    next.regs = {s.regs with rdi := s.regs.rdi + 8#64} ∧
      next.mem = s.mem ∧ next.rip = s.rip + 4#64 ∧ next.ms = none :=
  add_effect s running .rdi 8

theorem advance_output (s : Cpu) (running : s.ms = none) :
    let next := step instructions[7]! s
    next.regs = {s.regs with rsi := s.regs.rsi + 24#64} ∧
      next.mem = s.mem ∧ next.rip = s.rip + 4#64 ∧ next.ms = none :=
  add_effect s running .rsi 24

theorem second_call_effect (base : Val) (f : Cpu) (returned : f.rip = base + 18#64)
    (running : f.ms = none) (canonicalWriter : canonical (writer base) = true) :
    let c := secondCall f
    c.rip = writer base ∧ c.ms = none ∧
      c.regs = { f.regs with
        rsp := f.regs.rsp - 8#64
        rdi := f.mem.readSize .q f.regs.rsp + 8#64
        rsi := f.mem.readSize .q (f.regs.rsp + 8#64) + 24#64 } ∧
      c.mem = f.mem.writeSize .q (f.regs.rsp - 8#64) (base + 40#64) := by
  let a := step instructions[4]! f
  have ea := reload_input f running
  let b := step instructions[5]! a
  have eb := reload_output a ea.2.2.2
  let c := step instructions[6]! b
  have ec := advance_input b eb.2.2.2
  let d := step instructions[7]! c
  have ed := advance_output c ec.2.2.2
  have next : d.rip + 5#64 = base + 40#64 := by
    change (step instructions[7]! c).rip + 5#64 = _
    rw [ed.2.2.1]
    change ((step instructions[6]! b).rip + 4#64) + 5#64 = _
    rw [ec.2.2.1]
    change ((step instructions[5]! a).rip + 4#64 + 4#64) + 5#64 = _
    rw [eb.2.2.1, ea.2.2.1, returned]
    simp only [BitVec.add_assoc]
    rfl
  have calleePC : d.rip + 5#64 + placement.second = writer base := by rw [next]; exact (call_targets base).2
  have target : canonical (d.rip + 5#64 + placement.second) = true := by
    rw [calleePC]
    exact canonicalWriter
  have call := call_effect d ed.2.2.2 placement.second target
  refine ⟨call.1.trans calleePC, call.2.2.2, ?_, ?_⟩
  · change (step ⟨.call (.rel placement.second), 5⟩ d).regs = _
    rw [call.2.1, ed.1, ec.1, eb.1, ea.1, ea.2.1]
  · change (step ⟨.call (.rel placement.second), 5⟩ d).mem = _
    rw [call.2.2.1, next, ed.2.1, ec.2.1, eb.2.1, ea.2.1, ed.1, ec.1, eb.1, ea.1]

namespace Memory

def Agree (m n : Mem) (p : Val) (size : Nat) : Prop :=
  ∀ a, Span p size a → m.read a = n.read a

omit placement in
theorem Agree.readWord {m n : Mem} {p : Val} (h : Agree m n p 8) :
    m.readSize .q p = n.readSize .q p :=
  Mem.readN_congr _ _ _ 8 (fun i hi => h _ ⟨i, hi, rfl⟩)

theorem Agree.wrapperImage {m n : Mem} {p : Val}
    (h : Agree m n p 45) (image : loaded p n) : loaded p m := by
  unfold X86_64.loaded X86_64.memoryImage at *
  refine Eq.trans ?_ image
  apply List.map_congr_left
  intro i hi
  rw [h _ ⟨i, by simpa using hi, rfl⟩]

omit placement in
theorem Agree.writerImage {m n : Mem} {p : Val}
    (h : Agree m n p 68) (loaded : VarintPut.X86_64.ImageLoaded p n) :
    VarintPut.X86_64.ImageLoaded p m := by
  unfold VarintPut.X86_64.ImageLoaded VarintPut.X86_64.memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i hi
  rw [h _ ⟨i, by simpa using hi, rfl⟩]

omit placement in
theorem Agree.writeWord {m n : Mem} {p q word : Val} {size : Nat}
    (h : Agree m n p size) (apart : Disjoint p size q 8) :
    Agree (m.writeSize .q q word) n p size := by
  intro a region
  have eq := VarintPut.X86_64.writeN_frame m q a word 8
    (fun j hj addr => apart a region ⟨j, hj, addr⟩)
  exact eq.trans (h a region)

omit placement in
theorem readWord_disjoint (m : Mem) (p q word : Val) (apart : Disjoint p 8 q 8) :
    (m.writeSize .q q word).readSize .q p = m.readSize .q p :=
  ((show Agree m m p 8 from fun _ _ => rfl).writeWord apart).readWord

omit placement in
theorem eightByteSlots (p : Val) {i j : Nat} (hi : i < 5) (hj : j < 5) (hne : i ≠ j) :
    Disjoint (p + BitVec.ofNat 64 (8 * i)) 8 (p + BitVec.ofNat 64 (8 * j)) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have same : p + BitVec.ofNat 64 (8 * i + x) = p + BitVec.ofNat 64 (8 * j + y) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have nat := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 * i + x < 2^64 by omega),
    Nat.mod_eq_of_lt (show 8 * j + y < 2^64 by omega)] at nat
  exact hne (by omega)

end Memory

theorem saved_arguments (base : Val) (s : Cpu) (entry : Entry base s) :
    let c := firstCall s
    c.mem.readSize .q (privateStack s + 8#64) = s.regs.rdi ∧
      c.mem.readSize .q (privateStack s + 16#64) = s.regs.rsi := by
  obtain ⟨_, _, _, mem⟩ := first_call_effect base s entry.pc entry.running entry.target
  have offset8 : s.regs.rsp - 24#64 = privateStack s + 8#64 := by
    have h := stack_offset s 0#64
    simpa only [BitVec.add_zero] using h
  dsimp only
  rw [mem, offset8, BitVec.add_assoc (privateStack s) 8#64 8#64,
    show 8#64 + 8#64 = 16#64 by decide]
  have inCall : Disjoint (privateStack s + 8#64) 8 (privateStack s) 8 := by
    simpa using Memory.eightByteSlots (privateStack s) (i := 1) (j := 0) (by decide) (by decide) (by decide)
  have outCall : Disjoint (privateStack s + 16#64) 8 (privateStack s) 8 := by
    simpa using Memory.eightByteSlots (privateStack s) (i := 2) (j := 0) (by decide) (by decide) (by decide)
  have inOut : Disjoint (privateStack s + 8#64) 8 (privateStack s + 16#64) 8 :=
    Memory.eightByteSlots (privateStack s) (i := 1) (j := 2) (by decide) (by decide) (by decide)
  constructor
  · rw [Memory.readWord_disjoint _ _ _ _ inCall, Memory.readWord_disjoint _ _ _ _ inOut]
    exact readSize_writeSize_q _ _ _
  · rw [Memory.readWord_disjoint _ _ _ _ outCall]
    exact readSize_writeSize_q _ _ _

theorem second_call_facts (base : Val) (s f : Cpu) (entry : Entry base s)
    (returned : f.rip = (firstCall s).mem.readSize .q (firstCall s).regs.rsp)
    (fStack : f.regs.rsp = (firstCall s).regs.rsp + 8#64) (running : f.ms = none)
    (frame : ∀ a, ¬Span (firstCall s).regs.rsi 24 a → f.mem.read a = (firstCall s).mem.read a) :
    let c := secondCall f
    c.regs.rdi = s.regs.rdi + 8#64 ∧ c.regs.rsi = s.regs.rsi + 24#64 ∧
      c.regs.rsp = privateStack s ∧
      c.mem = f.mem.writeSize .q (privateStack s) (base + 40#64) ∧
      VarintPut.X86_64.Entry (writer base) c := by
  let a := firstCall s
  let c := secondCall f
  obtain ⟨_, _, aRegs, aMem⟩ := first_call_effect base s entry.pc entry.running entry.target
  have aSP : a.regs.rsp = privateStack s := congrArg Regs.rsp aRegs
  have aOut : a.regs.rsi = s.regs.rsi := by change (firstCall s).regs.rsi = _; rw [aRegs]
  have r1 : f.rip = base + 18#64 := by
    rw [returned, aSP, aMem]
    exact readSize_writeSize_q _ _ _
  have stack : f.regs.rsp = privateStack s + 8#64 := by rw [fStack, aSP]
  have cSP : f.regs.rsp - 8#64 = privateStack s := by rw [stack, BitVec.add_sub_cancel]
  obtain ⟨pc, run, regs, mem⟩ := second_call_effect base f r1 running entry.target
  obtain ⟨inSaved, outSaved⟩ := saved_arguments base s entry
  have stackAgree : Memory.Agree f.mem a.mem (privateStack s) 40 :=
    fun addr slot => frame addr fun ⟨i, hi, eq⟩ => entry.outputStack addr
      ⟨i, by omega, by change addr = a.regs.rsi + BitVec.ofNat 64 i at eq; rwa [aOut] at eq⟩ slot
  have readIn : f.mem.readSize .q f.regs.rsp = s.regs.rdi := by
    rw [stack]
    have agrees : Memory.Agree f.mem a.mem (privateStack s + 8#64) 8 :=
      fun _ slot => stackAgree _ (subspan (offset := 8) (by decide) slot)
    exact agrees.readWord.trans inSaved
  have readOut : f.mem.readSize .q (f.regs.rsp + 8#64) = s.regs.rsi := by
    rw [stack, BitVec.add_assoc, show 8#64 + 8#64 = 16#64 by decide]
    have agrees : Memory.Agree f.mem a.mem (privateStack s + 16#64) 8 :=
      fun _ slot => stackAgree _ (subspan (offset := 16) (by decide) slot)
    exact agrees.readWord.trans outSaved
  have input : c.regs.rdi = s.regs.rdi + 8#64 := by change (secondCall f).regs.rdi = _; rw [regs, readIn]
  have out : c.regs.rsi = s.regs.rsi + 24#64 := by change (secondCall f).regs.rsi = _; rw [regs, readOut]
  have sp : c.regs.rsp = privateStack s := by change (secondCall f).regs.rsp = _; rw [regs, cSP]
  have cm : c.mem = f.mem.writeSize .q (privateStack s) (base + 40#64) := by rw [mem, cSP]
  have returnPC : c.mem.readSize .q c.regs.rsp = base + 40#64 := by
    rw [cm, sp]
    exact readSize_writeSize_q _ _ _
  have inNat : (s.regs.rdi + 8#64).toNat = s.regs.rdi.toNat + 8 := by
    rw [BitVec.toNat_add]
    change (s.regs.rdi.toNat + 8) % 2^64 = _
    exact Nat.mod_eq_of_lt (by have h := entry.inputExtent; omega)
  have outNat : (s.regs.rsi + 24#64).toNat = s.regs.rsi.toNat + 24 := by
    rw [BitVec.toNat_add]
    change (s.regs.rsi.toNat + 24) % 2^64 = _
    exact Nat.mod_eq_of_lt (by have h := entry.outputExtent; omega)
  refine ⟨input, out, sp, cm, ?_, run, pc, entry.loopTarget, entry.exitTarget, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, entry.writerExtent, ?_⟩
  · have image : Memory.Agree f.mem a.mem (writer base) 68 := by
      intro addr code
      apply frame addr
      rw [aOut]
      exact fun ⟨i, hi, eq⟩ => entry.outputWriter addr ⟨i, by omega, eq⟩ code
    have apart : Disjoint (writer base) 68 (privateStack s) 8 :=
      fun addr code ⟨i, hi, eq⟩ => entry.stackCode addr code ⟨i, by omega, eq⟩
    rw [cm]
    exact (image.writeWord apart).writerImage (first_call_entry base s entry).loaded
  · rw [returnPC]
    exact entry.secondContinuation
  · rw [returnPC, relative_continuation]
    exact placement.secondReturnOutside
  · rw [out]
    intro i hi j hj eq
    exact entry.outputWriter _ (subspan (offset := 24) (by decide) ⟨j, hj, eq⟩) ⟨i, hi, rfl⟩
  · rw [sp, out]
    intro i hi j hj eq
    exact entry.outputStack _ (subspan (offset := 24) (by decide) ⟨j, hj, eq⟩) ⟨i, by omega, rfl⟩
  · rw [input, inNat]
    have h := entry.inputAligned
    omega
  · rw [out, outNat]
    have h := entry.outputAligned
    omega
  · rw [sp, privateStack_nat s entry.stackExtent]
    have h := entry.stackAligned
    have h32 := entry.stackExtent
    omega
  · rw [input, inNat]
    exact entry.inputExtent
  · rw [out, outNat]
    exact entry.outputExtent
  · rw [sp, privateStack_nat s entry.stackExtent]
    have le := BitVec.isLt s.regs.rsp
    omega
  · rw [input, out]
    intro addr inSpan outSpan
    exact entry.inputOutput addr (subspan (offset := 8) (by decide) inSpan)
      (subspan (offset := 24) (by decide) outSpan)

namespace Writer
open Libp2p.VarintPut.X86_64

omit placement in
theorem deterministic {base stop : Val} {s t u : Cpu} {first second : List Observation}
    (a : Replay base stop s first t) (b : Replay base stop s second u) : t = u := by
  induction a generalizing u second with
  | done s atStop =>
    cases b with
    | done => rfl
    | next _ beforeStop _ _ => contradiction
  | next _ beforeStop fetched _ ih =>
    cases b with
    | done _ atStop => contradiction
    | next _ _ fetched' rest =>
      have agree := Option.some.inj (fetched.symm.trans fetched')
      subst_vars
      exact ih rest

omit placement in
theorem call (base : Val) (s : Cpu) (entry : VarintPut.X86_64.Entry base s) :
    ∃ final, Run base s final ∧ final.regs.rax = 0 ∧ Output s final.mem ∧
      preservedRegs final.regs = preservedRegs s.regs ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
      (∀ event ∈ callTrace base s, Within (CallRead s) (VarintPut.X86_64.Region s.regs.rsi 24) event) ∧
      (∀ a, ¬VarintPut.X86_64.Region s.regs.rsi 24 a → final.mem.read a = s.mem.read a) ∧
      (callTrace base s).length ≤ 85 ∧ ambient final = ambient s := by
  obtain ⟨abi, run, regs, stack, ret, running⟩ := equal.abi base s entry
  obtain ⟨out, outRun, zero, result⟩ := equal.reference base s entry
  obtain ⟨mem, memRun, traceSafe, frame⟩ := equal.memorySafety base s entry
  obtain ⟨_, _, bound, _⟩ := equal.termination base s entry
  obtain ⟨eff, effRun, effects⟩ := equal.effects base s entry
  have outEq := deterministic outRun run
  have memEq := deterministic memRun run
  have effEq := deterministic effRun run
  subst out
  subst mem
  subst eff
  exact ⟨abi, run, zero, result, regs, stack, ret, running, traceSafe, frame, bound, effects⟩

end Writer
def epilogue (f : Cpu) : Cpu := advance [9, 10] f

theorem epilogue_effect (s f : Cpu) (running : f.ms = none)
    (sp : f.regs.rsp = privateStack s + 8#64)
    (target : canonical (f.mem.readSize .q s.regs.rsp) = true) :
    let final := epilogue f
    final.rip = f.mem.readSize .q s.regs.rsp ∧ final.mem = f.mem ∧
      final.regs = {f.regs with rsp := s.regs.rsp + 8#64} ∧ final.ms = none := by
  let a := step instructions[9]! f
  have adjust : a.regs = {f.regs with rsp := f.regs.rsp + 24#64} ∧
      a.mem = f.mem ∧ a.rip = f.rip + 4#64 ∧ a.ms = none := add_effect f running .rsp 24
  have stack : a.regs.rsp = s.regs.rsp := by
    change (step instructions[9]! f).regs.rsp = _
    rw [adjust.1]
    change f.regs.rsp + 24#64 = _
    rw [sp, BitVec.add_assoc, show 8#64 + 24#64 = 32#64 by decide, privateStack,
      BitVec.sub_add_cancel]
  have retTarget : canonical (a.mem.readSize .q a.regs.rsp) = true := by
    rw [adjust.2.1, stack]
    exact target
  have ret := VarintPut.X86_64.return_effect a adjust.2.2.2 retTarget
  refine ⟨?_, ret.2.1.trans adjust.2.1, ?_, ret.2.2.2⟩
  · change (step ⟨.ret, 1⟩ a).rip = _
    rw [ret.1, adjust.2.1, stack]
  · change (step ⟨.ret, 1⟩ a).regs = _
    rw [ret.2.2.1, stack, adjust.1]
    rfl

def fetchedStep (base : Val) (index : Nat) (s final : Cpu) : Prop :=
  s.ms = none ∧ fetch base s = some instructions[index]! ∧ final = step instructions[index]! s

theorem fetched_step (base : Val) (index : Nat) (s : Cpu) (site : index < offsets.length)
    (loaded : loaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[index]) :
    fetchedStep base index s (step instructions[index]! s) :=
  ⟨running, fetch_site base s index site loaded pc, rfl⟩

theorem first_call_fetched (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ a b c,
      fetchedStep base 0 s a ∧ fetchedStep base 1 a b ∧
      fetchedStep base 2 b c ∧ fetchedStep base 3 c (firstCall s) := by
  let a := step instructions[0]! s
  let b := step instructions[1]! a
  let c := step instructions[2]! b
  have aEffect := sub_stack s entry.running
  have am : a.mem = s.mem := aEffect.2.1
  have ap : a.rip = s.rip + 4#64 := aEffect.2.2.1
  have ar : a.regs.rsp = s.regs.rsp - 24#64 := by
    change (step instructions[0]! s).regs.rsp = _
    rw [aEffect.1]
  have aImage : loaded base a.mem := by rw [am]; exact entry.wrapperImage
  have bEffect := spill_input a aEffect.2.2.2
  have bm : b.mem = a.mem.writeSize .q a.regs.rsp a.regs.rdi := bEffect.1
  have br : b.regs.rsp = a.regs.rsp := congrArg Regs.rsp bEffect.2.1
  have br' : Disjoint base 45 a.regs.rsp 8 := by
    have offset := stack_offset s 0#64
    simp only [BitVec.add_zero] at offset
    rw [ar, offset]
    exact fun addr code slot => entry.stackWrapper addr code (subspan (offset := 8) (by decide) slot)
  have bImage : loaded base b.mem := by
    rw [bm]
    have ref : Memory.Agree a.mem a.mem base 45 := fun _ _ => rfl
    exact (ref.writeWord br').wrapperImage aImage
  have cEffect := spill_output b bEffect.2.2.2
  have cm : c.mem = b.mem.writeSize .q (b.regs.rsp + 8#64) b.regs.rsi := cEffect.1
  have cr' : Disjoint base 45 (b.regs.rsp + 8#64) 8 := by
    rw [br, ar, stack_offset s 8#64, BitVec.add_assoc (privateStack s), show 8#64 + 8#64 = 16#64 by decide]
    exact fun addr code slot => entry.stackWrapper addr code (subspan (offset := 16) (by decide) slot)
  have cImage : loaded base c.mem := by
    rw [cm]
    have ref : Memory.Agree b.mem b.mem base 45 := fun _ _ => rfl
    exact (ref.writeWord cr').wrapperImage bImage
  refine ⟨a, b, c, fetched_step base 0 s (by decide) entry.wrapperImage entry.running ?_,
    fetched_step base 1 a (by decide) aImage aEffect.2.2.2 ?_,
    fetched_step base 2 b (by decide) bImage bEffect.2.2.2 ?_,
    fetched_step base 3 c (by decide) cImage cEffect.2.2.2 ?_⟩
  · change s.rip = base + 0#64
    rw [BitVec.add_zero]
    exact entry.pc
  · rw [ap, entry.pc]
    rfl
  · change (step instructions[1]! a).rip = _
    rw [bEffect.2.2.1, ap, entry.pc, BitVec.add_assoc]
    rfl
  · change (step instructions[2]! b).rip = _
    rw [cEffect.2.2.1, bEffect.2.2.1, ap, entry.pc]
    simp only [BitVec.add_assoc]
    rfl

theorem second_call_fetched (base : Val) (f : Cpu)
    (image : loaded base f.mem) (running : f.ms = none) (ret : f.rip = base + 18#64) :
    ∃ a b c d, fetchedStep base 4 f a ∧ fetchedStep base 5 a b ∧
      fetchedStep base 6 b c ∧ fetchedStep base 7 c d ∧ fetchedStep base 8 d (secondCall f) := by
  let a := step instructions[4]! f
  let b := step instructions[5]! a
  let c := step instructions[6]! b
  let d := step instructions[7]! c
  have ha := reload_input f running
  have hb := reload_output a ha.2.2.2
  have hc := advance_input b hb.2.2.2
  have hd := advance_output c hc.2.2.2
  have ma : a.mem = f.mem := ha.2.1
  have mb : b.mem = a.mem := hb.2.1
  have mc : c.mem = b.mem := hc.2.1
  have md : d.mem = c.mem := hd.2.1
  have pa : a.rip = base + 22#64 := by
    change (step instructions[4]! f).rip = _
    rw [ha.2.2.1, ret, BitVec.add_assoc]
    rfl
  have pb : b.rip = base + 27#64 := by
    change (step instructions[5]! a).rip = _
    rw [hb.2.2.1, pa, BitVec.add_assoc]
    rfl
  have pc : c.rip = base + 31#64 := by
    change (step instructions[6]! b).rip = _
    rw [hc.2.2.1, pb, BitVec.add_assoc]
    rfl
  have pd : d.rip = base + 35#64 := by
    change (step instructions[7]! c).rip = _
    rw [hd.2.2.1, pc, BitVec.add_assoc]
    rfl
  exact ⟨a, b, c, d, fetched_step base 4 f (by decide) image running ret,
    fetched_step base 5 a (by decide) (ma.symm ▸ image) ha.2.2.2 pa,
    fetched_step base 6 b (by decide) ((mb.trans ma).symm ▸ image) hb.2.2.2 pb,
    fetched_step base 7 c (by decide) ((mc.trans (mb.trans ma)).symm ▸ image) hc.2.2.2 pc,
    fetched_step base 8 d (by decide) ((md.trans (mc.trans (mb.trans ma))).symm ▸ image) hd.2.2.2 pd⟩

theorem epilogue_fetched (base : Val) (f : Cpu)
    (image : loaded base f.mem) (running : f.ms = none) (ret : f.rip = base + 40#64) :
    ∃ a, fetchedStep base 9 f a ∧ fetchedStep base 10 a (epilogue f) := by
  let a := step instructions[9]! f
  have adjust := add_effect f running .rsp 24
  have mem : a.mem = f.mem := adjust.2.1
  have pc : a.rip = base + 44#64 := by
    change (step ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩ f).rip = _
    rw [adjust.2.2.1, ret, BitVec.add_assoc]
    rfl
  exact ⟨a, fetched_step base 9 f (by decide) image running ret,
    fetched_step base 10 a (by decide) (mem.symm ▸ image) adjust.2.2.2 pc⟩

def PrologueFetched (base : Val) (s : Cpu) : Prop :=
  ∃ a b c, fetchedStep base 0 s a ∧ fetchedStep base 1 a b ∧
    fetchedStep base 2 b c ∧ fetchedStep base 3 c (firstCall s)

def CallsFetched (base : Val) (f : Cpu) : Prop :=
  ∃ a b c d, fetchedStep base 4 f a ∧ fetchedStep base 5 a b ∧
    fetchedStep base 6 b c ∧ fetchedStep base 7 c d ∧ fetchedStep base 8 d (secondCall f)

def EpilogueFetched (base : Val) (f : Cpu) : Prop :=
  ∃ a, fetchedStep base 9 f a ∧ fetchedStep base 10 a (epilogue f)

theorem first_call_wrapper_image (base : Val) (s : Cpu) (entry : Entry base s) :
    loaded base (firstCall s).mem := by
  obtain ⟨_, _, _, mem⟩ := first_call_effect base s entry.pc entry.running entry.target
  have at8 : s.regs.rsp - 24#64 = privateStack s + 8#64 := by
    simpa only [BitVec.add_zero] using stack_offset s 0#64
  have at16 : s.regs.rsp - 24#64 + 8#64 = privateStack s + 16#64 := by
    rw [at8, BitVec.add_assoc]
    rfl
  have code0 : Disjoint base 45 (privateStack s) 8 :=
    fun addr code ⟨i, hi, eq⟩ => entry.stackWrapper addr code ⟨i, by omega, eq⟩
  have code8 : Disjoint base 45 (privateStack s + 8#64) 8 :=
    fun addr code stk => entry.stackWrapper addr code (subspan (offset := 8) (by decide) stk)
  have code16 : Disjoint base 45 (privateStack s + 16#64) 8 :=
    fun addr code stk => entry.stackWrapper addr code (subspan (offset := 16) (by decide) stk)
  have original : Memory.Agree s.mem s.mem base 45 := fun _ _ => rfl
  rw [mem, at16, at8]
  exact (((original.writeWord code8).writeWord code16).writeWord code0).wrapperImage entry.wrapperImage

set_option linter.unusedSimpArgs false in
theorem fetched_ambient {base : Val} {i : Nat} {s t : Cpu}
    (inBounds : i < instructions.length) (run : fetchedStep base i s t) :
    VarintPut.X86_64.ambient t = VarintPut.X86_64.ambient s := by
  obtain ⟨running, _, rfl⟩ := run
  have member := List.getElem_mem (l := instructions) inBounds
  have inst_eq := getElem!_pos instructions i inBounds
  rw [inst_eq]
  generalize instructions[i] = inst at member ⊢
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [VarintPut.X86_64.ambient, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2,
    Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.setRipChecked, Cpu.halt, Cpu.push,
    Value.trunc, Ea.addr, Ea.offset, Regs.get, Regs.set]
  all_goals repeat' (first | split | simp_all)

theorem prologue_ambient {base : Val} {s : Cpu} (run : PrologueFetched base s) :
    VarintPut.X86_64.ambient (firstCall s) = VarintPut.X86_64.ambient s := by
  obtain ⟨a, b, c, h0, h1, h2, h3⟩ := run
  exact (fetched_ambient (by change _ < 11; decide) h3).trans ((fetched_ambient (by change _ < 11; decide) h2).trans
    ((fetched_ambient (by change _ < 11; decide) h1).trans (fetched_ambient (by change _ < 11; decide) h0)))

theorem second_call_ambient {base : Val} {s : Cpu} (run : CallsFetched base s) :
    VarintPut.X86_64.ambient (secondCall s) = VarintPut.X86_64.ambient s := by
  obtain ⟨a, b, c, d, h4, h5, h6, h7, h8⟩ := run
  exact (fetched_ambient (by change _ < 11; decide) h8).trans ((fetched_ambient (by change _ < 11; decide) h7).trans
    ((fetched_ambient (by change _ < 11; decide) h6).trans ((fetched_ambient (by change _ < 11; decide) h5).trans
      (fetched_ambient (by change _ < 11; decide) h4))))

theorem epilogue_ambient {base : Val} {s : Cpu} (run : EpilogueFetched base s) :
    VarintPut.X86_64.ambient (epilogue s) = VarintPut.X86_64.ambient s := by
  obtain ⟨a, h9, h10⟩ := run
  exact (fetched_ambient (by change _ < 11; decide) h10).trans (fetched_ambient (by change _ < 11; decide) h9)

def privateAbi (r : Regs) : Regs :=
  { r with rax := 0, rcx := 0, rdx := 0, rdi := 0, rsi := 0, rsp := 0 }

omit placement in
private theorem writer_abi {first last : Regs}
    (same : VarintPut.X86_64.preservedRegs last = VarintPut.X86_64.preservedRegs first) :
    privateAbi last = privateAbi first := by
  have masked := congrArg privateAbi same
  exact masked

theorem serial_execution (base : Val) (s : Cpu) (entry : Entry base s) :
    let c1 := firstCall s
    ∃ f1 f2 final, let c2 := secondCall f1
      VarintPut.X86_64.Run (writer base) c1 f1 ∧ VarintPut.X86_64.Run (writer base) c2 f2 ∧
      PrologueFetched base s ∧ CallsFetched base f1 ∧ EpilogueFetched base f2 ∧ final = epilogue f2 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.regs.rax = 0 ∧
      VarintPut.X86_64.Output c1 final.mem ∧ VarintPut.X86_64.Output c2 final.mem ∧
      (∀ a, ¬Span (privateStack s) 32 a → ¬Span s.regs.rsi 48 a → final.mem.read a = s.mem.read a) ∧
      c1.mem.readSize .q c1.regs.rdi = s.mem.readSize .q s.regs.rdi ∧
      c2.mem.readSize .q c2.regs.rdi = s.mem.readSize .q (s.regs.rdi + 8#64) ∧
      VarintPut.X86_64.ambient final = VarintPut.X86_64.ambient s ∧
      privateAbi final.regs = privateAbi s.regs ∧
      f1.rip = base + 18#64 ∧ f2.rip = base + 40#64 ∧
      f1.regs.rsp = privateStack s + 8#64 ∧ f2.regs.rsp = privateStack s + 8#64 ∧
      c1.regs.rdi = s.regs.rdi ∧ c1.regs.rsi = s.regs.rsi ∧ c1.regs.rsp = privateStack s ∧
      c2.regs.rdi = s.regs.rdi + 8#64 ∧ c2.regs.rsi = s.regs.rsi + 24#64 ∧ c2.regs.rsp = privateStack s ∧
      VarintPut.X86_64.Entry (writer base) c2 ∧
      (VarintPut.X86_64.callTrace (writer base) c1).length +
        (VarintPut.X86_64.callTrace (writer base) c2).length + 11 ≤ 181 ∧ final.ms = none := by
  let c1 := firstCall s
  obtain ⟨f1, run1, _, out1, regs1, sp1, ret1, running1, _, frame1, bound1, ambient1⟩ :=
    Writer.call (writer base) c1 (first_call_entry base s entry)
  let c2 := secondCall f1
  obtain ⟨inC2, outC2, spC2, memC2, entry2⟩ := second_call_facts base s f1 entry ret1 sp1 running1 frame1
  obtain ⟨f2, run2, zero2, out2, regs2, sp2, ret2, running2, _, frame2, bound2, ambient2⟩ :=
    Writer.call (writer base) c2 entry2
  obtain ⟨_, _, c1Regs, c1Mem⟩ := first_call_effect base s entry.pc entry.running entry.target
  have c1SP : c1.regs.rsp = privateStack s := congrArg Regs.rsp c1Regs
  have ret1PC : f1.rip = base + 18#64 := by
    rw [ret1, c1SP]
    change (firstCall s).mem.readSize .q (privateStack s) = _
    rw [c1Mem]
    exact readSize_writeSize_q _ _ _
  have ret2PC : f2.rip = base + 40#64 := by
    rw [ret2, spC2, memC2]
    exact readSize_writeSize_q _ _ _
  have firstOut : c1.regs.rsi = s.regs.rsi := by change (firstCall s).regs.rsi = _; rw [c1Regs]
  have atCallerStack : s.regs.rsp = privateStack s + 32#64 := by
    rw [privateStack, BitVec.sub_add_cancel]
  have callerSlot {a : Val} (addr : Span s.regs.rsp 8 a) : Span (privateStack s) 40 a := by
    rw [atCallerStack] at addr
    exact subspan (offset := 32) (by decide) addr
  have stackFirst : Memory.Agree f1.mem c1.mem s.regs.rsp 8 := by
    intro addr slot
    apply frame1 addr
    rw [firstOut]
    exact fun ⟨i, hi, hit⟩ => entry.outputStack addr ⟨i, by omega, hit⟩ (callerSlot slot)
  have stackSecond : Memory.Agree f2.mem c2.mem s.regs.rsp 8 := by
    intro addr slot
    apply frame2 addr
    rw [outC2]
    exact fun hit => entry.outputStack addr (subspan (offset := 24) (by decide) hit) (callerSlot slot)
  have disjoint {i : Nat} (hi : i < 4) :
      Disjoint s.regs.rsp 8 (privateStack s + BitVec.ofNat 64 (8 * i)) 8 := by
    rw [atCallerStack]
    exact Memory.eightByteSlots (privateStack s) (i := 4) (j := i) (by decide) (by omega) (by omega)
  have d0 : Disjoint s.regs.rsp 8 (privateStack s) 8 := by simpa using disjoint (i := 0) (by decide)
  have initialRet : c1.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    have saveIn : s.regs.rsp - 24#64 = privateStack s + 8#64 := by
      simpa only [BitVec.add_zero] using stack_offset s 0#64
    change (firstCall s).mem.readSize .q s.regs.rsp = _
    rw [c1Mem, saveIn, BitVec.add_assoc (privateStack s) 8#64 8#64,
      show 8#64 + 8#64 = 16#64 by decide,
      Memory.readWord_disjoint _ _ _ _ d0,
      Memory.readWord_disjoint _ _ _ _ (disjoint (i := 2) (by decide)),
      Memory.readWord_disjoint _ _ _ _ (disjoint (i := 1) (by decide))]
  have finalRet : f2.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [stackSecond.readWord, memC2, Memory.readWord_disjoint _ _ _ _ d0,
      stackFirst.readWord, initialRet]
  have target : canonical (f2.mem.readSize .q s.regs.rsp) = true := by
    rw [finalRet]
    exact entry.returnTarget
  let final := epilogue f2
  obtain ⟨ret, mem, regs, live⟩ := epilogue_effect s f2 running2 (by rw [sp2, spC2]; rfl) target
  have survives : Memory.Agree final.mem f1.mem c1.regs.rsi 24 := by
    intro addr part
    have disjointOut : ¬Span c2.regs.rsi 24 addr := by
      rw [outC2]
      exact results_disjoint _ _ (firstOut ▸ part)
    have pushesElsewhere : ¬Span (privateStack s) 8 addr := by
      intro pushed
      have original : Span s.regs.rsi 48 addr := by
        rw [firstOut] at part
        obtain ⟨i, hi, eq⟩ := part
        exact ⟨i, by omega, eq⟩
      obtain ⟨j, hj, eq⟩ := pushed
      exact entry.outputStack addr original ⟨j, by omega, eq⟩
    rw [show final.mem = f2.mem from mem, frame2 addr disjointOut, memC2]
    exact VarintPut.X86_64.writeN_frame _ _ _ _ 8 (fun j hj eq => pushesElsewhere ⟨j, hj, eq⟩)
  have firstBytes : VarintPut.X86_64.Output c1 final.mem := by
    constructor
    · intro i hi
      exact (survives _ ⟨i, by omega, rfl⟩).trans (out1.1 i hi)
    · intro i hi
      exact (survives _ ⟨8 + i, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩).trans (out1.2 i hi)
  have code1 : Memory.Agree f1.mem c1.mem base 45 := by
    intro addr code
    apply frame1
    rw [firstOut]
    exact fun ⟨i, hi, eq⟩ => entry.outputWrapper addr ⟨i, by omega, eq⟩ code
  have firstImage := code1.wrapperImage (first_call_wrapper_image base s entry)
  have secondEntryImage : loaded base c2.mem := by
    rw [memC2]
    have original : Memory.Agree f1.mem f1.mem base 45 := fun _ _ => rfl
    have apart : Disjoint base 45 (privateStack s) 8 :=
      fun addr code ⟨i, hi, eq⟩ => entry.stackWrapper addr code ⟨i, by omega, eq⟩
    exact (original.writeWord apart).wrapperImage firstImage
  have code2 : Memory.Agree f2.mem c2.mem base 45 := by
    intro addr code
    apply frame2
    rw [outC2]
    exact fun part => entry.outputWrapper addr (subspan (offset := 24) (by decide) part) code
  have secondImage := code2.wrapperImage secondEntryImage
  have prologueFrame (addr : Val) (outside : ¬Span (privateStack s) 32 addr) :
      c1.mem.read addr = s.mem.read addr := by
    have eight : s.regs.rsp - 24#64 = privateStack s + 8#64 := by
      simpa only [BitVec.add_zero] using stack_offset s 0#64
    have sixteen : s.regs.rsp - 24#64 + 8#64 = privateStack s + 16#64 := by
      rw [eight, BitVec.add_assoc]
      rfl
    change (firstCall s).mem.read addr = _
    rw [c1Mem, sixteen, eight]
    have w0 : ∀ i < 8, addr ≠ privateStack s + BitVec.ofNat 64 i :=
      fun i hi eq => outside ⟨i, by omega, eq⟩
    have w8 : ∀ i < 8, addr ≠ privateStack s + 8#64 + BitVec.ofNat 64 i :=
      fun i hi eq => outside (subspan (offset := 8) (by decide) ⟨i, hi, eq⟩)
    have w16 : ∀ i < 8, addr ≠ privateStack s + 16#64 + BitVec.ofNat 64 i :=
      fun i hi eq => outside (subspan (offset := 16) (by decide) ⟨i, hi, eq⟩)
    exact (VarintPut.X86_64.writeN_frame _ _ _ _ 8 w0).trans
      ((VarintPut.X86_64.writeN_frame _ _ _ _ 8 w16).trans (VarintPut.X86_64.writeN_frame _ _ _ _ 8 w8))
  have secondPush (addr : Val) (outside : ¬Span (privateStack s) 32 addr) :
      c2.mem.read addr = f1.mem.read addr := by
    rw [memC2]
    exact VarintPut.X86_64.writeN_frame _ _ _ _ 8 (fun i hi eq => outside ⟨i, by omega, eq⟩)
  have fullFrame (addr : Val) (outsideStack : ¬Span (privateStack s) 32 addr)
      (outsideOut : ¬Span s.regs.rsi 48 addr) : final.mem.read addr = s.mem.read addr := by
    have outsideFirst : ¬Span c1.regs.rsi 24 addr := by
      rw [firstOut]
      exact fun ⟨i, hi, eq⟩ => outsideOut ⟨i, by omega, eq⟩
    have outsideSecond : ¬Span c2.regs.rsi 24 addr := by
      rw [outC2]
      exact fun part => outsideOut (subspan (offset := 24) (by decide) part)
    rw [show final.mem = f2.mem from mem, frame2 addr outsideSecond, secondPush addr outsideStack,
      frame1 addr outsideFirst, prologueFrame addr outsideStack]
  have firstRead : c1.mem.readSize .q c1.regs.rdi = s.mem.readSize .q s.regs.rdi := by
    have input : c1.regs.rdi = s.regs.rdi := by change (firstCall s).regs.rdi = _; rw [c1Regs]
    rw [input]
    apply Memory.Agree.readWord
    intro addr ⟨i, hi, eq⟩
    exact prologueFrame addr fun ⟨j, hj, h⟩ =>
      entry.inputStack addr ⟨i, by omega, eq⟩ ⟨j, by omega, h⟩
  have secondRead : c2.mem.readSize .q c2.regs.rdi = s.mem.readSize .q (s.regs.rdi + 8#64) := by
    rw [inC2]
    apply Memory.Agree.readWord
    intro addr slot
    have input := subspan (offset := 8) (by decide : 8 + 8 ≤ 16) slot
    have outsideStack : ¬Span (privateStack s) 32 addr :=
      fun ⟨j, hj, h⟩ => entry.inputStack addr input ⟨j, by omega, h⟩
    have outsideOutput : ¬Span c1.regs.rsi 24 addr := by
      rw [firstOut]
      exact fun ⟨j, hj, h⟩ => entry.inputOutput addr input ⟨j, by omega, h⟩
    rw [secondPush addr outsideStack, frame1 addr outsideOutput, prologueFrame addr outsideStack]
  let start := first_call_fetched base s entry
  let middle := second_call_fetched base f1 firstImage running1 ret1PC
  let finish := epilogue_fetched base f2 secondImage running2 ret2PC
  have ambient : VarintPut.X86_64.ambient final = VarintPut.X86_64.ambient s :=
    (epilogue_ambient finish).trans (ambient2.trans
      ((second_call_ambient middle).trans (ambient1.trans (prologue_ambient start))))
  have callerAbi : privateAbi final.regs = privateAbi s.regs := by
    have c1Abi : privateAbi c1.regs = privateAbi s.regs := by
      change privateAbi (firstCall s).regs = _
      rw [c1Regs]
      rfl
    have c2Abi : privateAbi c2.regs = privateAbi f1.regs := by
      have changed := (second_call_effect base f1 ret1PC running1 entry.target).2.2.1
      change privateAbi (secondCall f1).regs = _
      rw [changed]
      rfl
    change privateAbi (epilogue f2).regs = _
    rw [regs]
    exact (writer_abi regs2).trans (c2Abi.trans ((writer_abi regs1).trans c1Abi))
  have firstIn : c1.regs.rdi = s.regs.rdi := by
    change (firstCall s).regs.rdi = _
    rw [c1Regs]
  refine ⟨f1, f2, final, run1, run2, start, middle, finish,
    rfl, ret.trans finalRet, ?_, ?_, firstBytes, mem.symm ▸ out2, fullFrame, firstRead, secondRead, ambient, callerAbi,
    ret1PC, ret2PC, sp1.trans (congrArg (· + 8) c1SP), sp2.trans (congrArg (· + 8) spC2),
    firstIn, firstOut, c1SP, inC2, outC2, spC2, entry2, ?_, live⟩
  · change (epilogue f2).regs.rsp = _
    rw [regs]
  · change (epilogue f2).regs.rax = _
    rw [regs]
    exact zero2
  · change (VarintPut.X86_64.callTrace (writer base) c1).length +
      (VarintPut.X86_64.callTrace (writer base) c2).length + 11 ≤ 181
    omega

open VarintPut.X86_64 (Observation callTrace)

inductive Invocation (base : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Invocation base s [] s
  | localStep {s after final : Cpu} {i : Nat} {trace : List Observation} :
      fetchedStep base i s after → Invocation base after trace final →
      Invocation base s (observe s instructions[i]! :: trace) final
  | writerStep {s after final : Cpu} {trace : List Observation} :
      VarintPut.X86_64.Run (writer base) s after → Invocation base after trace final →
      Invocation base s (callTrace (writer base) s ++ trace) final

theorem combined_trace (base : Val) (s f1 f2 : Cpu)
    (run1 : VarintPut.X86_64.Run (writer base) (firstCall s) f1)
    (run2 : VarintPut.X86_64.Run (writer base) (secondCall f1) f2)
    (prologue : PrologueFetched base s) (calls : CallsFetched base f1) (ending : EpilogueFetched base f2)
    (bound : (callTrace (writer base) (firstCall s)).length +
      (callTrace (writer base) (secondCall f1)).length + 11 ≤ 181) :
    ∃ trace, Invocation base s trace (epilogue f2) ∧ trace.length ≤ 181 := by
  obtain ⟨a, b, c, t0, t1, t2, t3⟩ := prologue
  obtain ⟨d, e, f, g, t4, t5, t6, t7, t8⟩ := calls
  obtain ⟨h, t9, t10⟩ := ending
  let tail := Invocation.localStep t9 (Invocation.localStep t10 (.done _))
  let second := Invocation.writerStep run2 tail
  let middle := Invocation.localStep t4 (Invocation.localStep t5
    (Invocation.localStep t6 (Invocation.localStep t7 (Invocation.localStep t8 second))))
  let first := Invocation.writerStep run1 middle
  let all := Invocation.localStep t0 (Invocation.localStep t1
    (Invocation.localStep t2 (Invocation.localStep t3 first)))
  refine ⟨_, all, ?_⟩
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

theorem traced_execution (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ intermediate final trace, Invocation base s trace final ∧ trace.length ≤ 181 ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ final.regs.rax = 0 ∧
      VarintPut.X86_64.Output (firstCall s) final.mem ∧
      VarintPut.X86_64.Output (secondCall intermediate) final.mem ∧
      (∀ a, ¬Span (privateStack s) 32 a → ¬Span s.regs.rsi 48 a → final.mem.read a = s.mem.read a) ∧
      (firstCall s).mem.readSize .q (firstCall s).regs.rdi = s.mem.readSize .q s.regs.rdi ∧
      (secondCall intermediate).mem.readSize .q (secondCall intermediate).regs.rdi =
        s.mem.readSize .q (s.regs.rdi + 8#64) ∧
      VarintPut.X86_64.ambient final = VarintPut.X86_64.ambient s ∧ privateAbi final.regs = privateAbi s.regs := by
  obtain ⟨f1, f2, final, run1, run2, prologue, calls, ending, rfl, pc, sp, status, first, second, frame,
    input1, input2, ambient, abi, _, _, _, _, _, _, _, _, _, _, _, bound, _⟩ := serial_execution base s entry
  obtain ⟨trace, run, length⟩ := combined_trace base s f1 f2 run1 run2 prologue calls ending bound
  exact ⟨f1, epilogue f2, trace, run, length, pc, sp, status, first, second, frame, input1, input2, ambient, abi⟩

end Libp2p.MplexHeader.X86_64
