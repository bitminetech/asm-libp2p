import Models.PeerIdProtoX86_64Trace
import Proofs.PeerIdProtoX86_64Grants

namespace Libp2p.PeerIdProto.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

variable {b : Val} {d : Relocation} {s t : Cpu}

theorem fetch_step (e : Entry b d s) (i : Nat) (h : i < offsets.length)
    (pc : t.rip = b + word offsets[i]!) (live : t.ms = none)
    (stable : Stable (buffers b d s) (byteView s.mem) (byteView t.mem))
    (obs : operands (instructions d)[i]! t = some (touches (buffers b d s) i)) :
    Fetched b d (buffers b d s) i t := by
  refine ⟨h,pc,live,?_,?_,obs⟩
  · intro j hj
    have eq : (byteView t.mem).cells (b + word j) = (byteView s.mem).cells (b + word j) :=
      stable.frame _ (e.valid.outside e.valid.wrapper e.valid.stackText j hj) (e.valid.away e.valid.wrapper e.valid.dstText j hj)
    have hr : (byteView t.mem).read8 (b + word j) = (byteView s.mem).read8 (b + word j) := by
      unfold Arm64.Memory.read8
      rw [eq]
    exact hr.trans (e.code j hj)
  · have map := congrArg (fun l : List (Option Instr) => l[i]?) (image_decode d)
    have fit : i < (instructions d).length := h
    simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem fit,
      Option.map_some] at map
    simpa only [getElem!_pos, h, fit] using Option.some.inj map

theorem preserved (s : Cpu) (sp a p : Val) (j : Fin 6) :
    ({s.regs with rsp := sp, rax := a, rsi := p} : Regs).get (savedReg j) =
      s.regs.get (savedReg j) := by
  interval_cases j <;> rfl

private theorem mask64 (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem reserve (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ s
    t.regs = {s.regs with rsp := s.regs.rsp - 8} ∧ t.mem = s.mem ∧ t.rip = s.rip + 4 ∧
    t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.sub, Flags.subResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState]

set_option linter.unusedSimpArgs false in
theorem putWord (s : Cpu) (live : s.ms = none) (off : Val) (width : Nat) :
    let t := step ⟨.mov .q (.mem {base := some .rsi, disp := off}) (.reg .rax), width⟩ s
    t.regs = s.regs ∧ t.mem = s.mem.writeSize .q (s.regs.rsi + off) s.regs.rax ∧
    t.rip = s.rip + word width ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, mask64, Regs.get, platformState]

set_option linter.unusedSimpArgs false in
theorem loadWord (s : Cpu) (live : s.ms = none) (src : GPR) (off : Val) (width : Nat) :
    let t := step ⟨.mov .q (.reg .rax) (.mem {base := some src, disp := off}), width⟩ s
    t.regs = {s.regs with rax := s.mem.readSize .q (s.regs.get src + off)} ∧ t.mem = s.mem ∧
    t.rip = s.rip + word width ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc, Size.mask, mask64, Regs.get, Regs.set, platformState, word]

set_option linter.unusedSimpArgs false in
theorem enter (s : Cpu) (live : s.ms = none) (disp : Val)
    (target : canonical (s.rip + 5 + disp) = true) :
    let t := step ⟨.call (.rel disp), 5⟩ s
    t.regs = {s.regs with rsp := s.regs.rsp - 8} ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (s.rip + 5) ∧
    t.rip = s.rip + 5 + disp ∧ t.ms = none ∧ platformState t = platformState s := by
  change canonical (s.rip + 5#64 + disp) = true at target
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.push, Cpu.setReg, Cpu.writeMem, Cpu.setRip,
    Regs.get, Regs.set, target, Value.writeView, Value.trunc, Size.mask, platformState]

set_option linter.unusedSimpArgs false
theorem trunc_quad (a : Val) : Value.trunc .q a = a := mask64 a
def compare (s : Cpu) (r : GPR) (value : Val) (width : Nat) : Cpu :=
  (s.setFlags (Flags.sub .q (s.regs.get r) value s.flags)).setRip (s.rip + BitVec.ofNat 64 width)

@[simp] theorem compare_immediate (s : Cpu) (r : GPR) (value : Val) (width : Nat) (running : s.ms = none) :
    step ⟨.bin .cmp .q (.reg r) (.imm value), width⟩ s = compare s r value width := by
  simp [step, compare, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

@[simp] theorem condition_above (f : Flags) (a b : Val) :
    Cc.eval .a (Flags.sub .q a b f) = decide (b.toNat < a.toNat) := by
  have sub_eq (x y : BitVec 64) : (x - y == 0#64) = (x == y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, trunc_quad,
    Value.isZero, Flags.subResult]
  change (!decide (a.toNat < b.toNat) && !((a : BitVec 64) - b == 0#64)) = _
  rw [sub_eq a b]
  by_cases h : a = b
  · simp [h]
  · have ne : a.toNat ≠ b.toNat := fun eq => h (BitVec.eq_of_toNat_eq eq)
    apply Bool.eq_iff_iff.mpr
    simp [h]
    omega

theorem above (s : Cpu) (live : s.ms = none) (valid : canonical (s.rip + 61#64) = true) :
    let t := step ⟨.jcc .a 59,2⟩ s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ platformState t = platformState s ∧
    t.rip = (if Cc.eval .a s.flags then s.rip + 61 else s.rip + 2) := by
  cases cf : s.flags.cf <;> cases zf : s.flags.zf <;>
    simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setRip, Cpu.setRipChecked,
      Cc.eval, BitVec.add_assoc, cf, zf, valid,platformState]

theorem skip (s : Cpu) (live : s.ms = none) (valid : canonical (s.rip + 24#64) = true) :
    let t := step ⟨.jmp (.rel 22),2⟩ s
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ platformState t = platformState s ∧
    t.rip = s.rip + 24 := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setRip, Cpu.setRipChecked,
      BitVec.add_assoc, valid,platformState]

theorem effect4 (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.shift .shl .q (.reg .rax) (.imm8 56), 4⟩ s
    t.regs = {s.regs with rax := s.regs.rax <<< 56} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 4 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, tag,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.shiftCount, Flags.add, Flags.addResult, Cpu.undefBit,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState] <;> try rfl

theorem effect18 (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s
    t.regs = {s.regs with rax := 0} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 2 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, tag,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.shiftCount, Flags.add, Flags.addResult, Cpu.undefBit,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState] <;> try rfl

theorem effect20 (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.mov .q (.reg .rax) (.imm 0x2012000000000000), 10⟩ s
    t.regs = {s.regs with rax := tag} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 10 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, tag,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.shiftCount, Flags.add, Flags.addResult, Cpu.undefBit,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState] <;> try rfl

theorem effect22 (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .add .q (.reg .rsi) (.imm 8), 4⟩ s
    t.regs = {s.regs with rsi := s.regs.rsi + 8} ∧ t.mem = s.mem ∧
    t.rip = s.rip + 4 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, tag,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.shiftCount, Flags.add, Flags.addResult, Cpu.undefBit,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState] <;> try rfl


end Libp2p.PeerIdProto.X86_64
