import Models.VarintGetX86_64
import Proofs.VarintGetLoop
import Proofs.ShellSizeX86_64Steps

namespace Libp2p.VarintGet.X86_64

open X86

theorem load_prefix (s : Cpu) (running : s.ms = none) :
    step ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .r9}), 5⟩ s =
      (s.setReg .d .r10 (Value.trunc .b (s.mem.readSize .b (s.regs.get .rdi + s.regs.get .r9)))).setRip
        (s.rip + 5) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.readMem,
    Ea.addr, Ea.offset, Value.zext, Scale.toVal]

theorem compare_extent (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r9) (.reg .rsi), 3⟩ s =
      (s.setFlags (Flags.sub .q (s.regs.get .r9) (s.regs.get .rsi) s.flags)).setRip
        (s.rip + 3) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

theorem branch_extent (flags : Flags) (index extent : Val) :
    Cc.eval .ae (Flags.sub .q index extent flags) = decide (extent.toNat ≤ index.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Value.uval, ShellSize.X86_64.trunc_quad,
    Bool.not_eq_eq_eq_not]
  apply Bool.eq_iff_iff.mpr
  simp

theorem validPath_run (base : Val) (sites : List Site) (s : Cpu)
    (path : ValidPath base sites s) : Run base s (replay sites s).2 (replay sites s).1 := by
  induction sites generalizing s with
  | nil => exact .done _
  | cons site rest ih =>
    obtain ⟨⟨loaded, running, pc⟩, tail⟩ := path
    have fetched := fetch_site base s site.val site.isLt loaded pc
    have fetched' : fetch base s = some instructions[site.val] := by
      simpa only [getElem!_pos, show site.val < instructions.length from site.isLt] using fetched
    exact .next running fetched' (ih _ tail)

theorem replay_append (front tail : List Site) (s : Cpu) :
    replay (front ++ tail) s =
      let first := replay front s
      let last := replay tail first.1
      (last.1, first.2 ++ last.2) := by
  induction front generalizing s with
  | nil => rfl
  | cons site rest ih => simp only [List.cons_append, replay, ih]

theorem validPath_append (base : Val) (front tail : List Site) (s : Cpu) :
    ValidPath base (front ++ tail) s ↔ ValidPath base front s ∧
      ValidPath base tail (replay front s).1 := by
  induction front generalizing s with
  | nil => simp [ValidPath, replay]
  | cons site rest ih => simp only [List.cons_append, ValidPath, replay, ih, and_assoc]

theorem mov_d (s : Cpu) (dst src : GPR) (running : s.ms = none) :
    step ⟨.mov .d (.reg dst) (.reg src), 3⟩ s =
      (s.setReg .d dst (Value.trunc .d (s.regs.get src))).setRip (s.rip + 3) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]

theorem cmp_imm (s : Cpu) (size : Size) (reg : GPR) (value : Val) (len : Nat)
    (running : s.ms = none) :
    step ⟨.bin .cmp size (.reg reg) (.imm value), len⟩ s =
      (s.setFlags (Flags.sub size (Value.trunc size (s.regs.get reg)) (Value.trunc size value) s.flags)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

theorem test_imm (s : Cpu) (size : Size) (reg : GPR) (value : Val) (len : Nat)
    (running : s.ms = none) :
    step ⟨.bin .test size (.reg reg) (.imm value), len⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic size (Value.trunc size (Value.trunc size (s.regs.get reg) &&& Value.trunc size value))
        s.undefBit.1 s.flags))).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

theorem test_same (s : Cpu) (size : Size) (reg : GPR) (len : Nat) (running : s.ms = none) :
    step ⟨.bin .test size (.reg reg) (.reg reg), len⟩ s =
      ((s.undefBit.2.setFlags (Flags.logic size (Value.trunc size (s.regs.get reg))
        s.undefBit.1 s.flags))).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg]

theorem add_d (s : Cpu) (reg : GPR) (value : Val) (len : Nat) (running : s.ms = none) :
    step ⟨.bin .add .d (.reg reg) (.imm value), len⟩ s =
      ((s.setFlags (Flags.add .d (Value.trunc .d (s.regs.get reg)) (Value.trunc .d value) s.flags)).setReg .d reg
        (Flags.addResult .d (Value.trunc .d (s.regs.get reg)) (Value.trunc .d value))).setRip
          (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]

theorem and_d (s : Cpu) (reg : GPR) (value : Val) (len : Nat) (running : s.ms = none) :
    step ⟨.bin .and .d (.reg reg) (.imm value), len⟩ s =
      let out := Value.trunc .d (Value.trunc .d (s.regs.get reg) &&& Value.trunc .d value)
      ((s.undefBit.2.setFlags (Flags.logic .d out s.undefBit.1 s.flags)).setReg .d reg out).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg]

theorem increment (s : Cpu) (reg : GPR) (len : Nat) (running : s.ms = none) :
    step ⟨.un .inc .q (.reg reg), len⟩ s =
      ((s.setFlags (Flags.inc .q (s.regs.get reg) s.flags)).setReg .q reg
        (s.regs.get reg + 1)).setRip (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Flags.addResult]

def shifted (s : Cpu) (amount : Nat) : Cpu :=
  let input := s.regs.get .rax
  let result := input <<< amount
  let updated := if amount = 0 then s else
    let (cf, first) := s.undefBit
    let (of, second) := first.undefBit
    let (af, third) := second.undefBit
    third.setFlags (Flags.shiftFlags .shl .q input result amount cf of af s.flags)
  (updated.setReg .q .rax result).setRip (s.rip + 3)

theorem shift_rax (s : Cpu) (running : s.ms = none) :
    step ⟨.shift .shl .q (.reg .rax) .cl, 3⟩ s =
      shifted s (Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8)) := by
  simp [step, shifted, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg]
  split <;> rfl

end Libp2p.VarintGet.X86_64
