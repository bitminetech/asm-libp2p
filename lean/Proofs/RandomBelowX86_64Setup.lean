import Proofs.RandomBelowX86_64Start
import Proofs.RandomBelowFrame

namespace Libp2p.RandomBelow.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
variable {q : Layout} {x n : Word}

theorem effect4 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 4 s = (s.setReg .q .rsi (s.mem.readSize .q (s.regs.rsp + 32#64))).setRip (s.rip + 5) := by
  change step ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 32}), 5⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,
    show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]

theorem effect5 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 5 s = (s.setReg .q .rdx (s.mem.readSize .q s.regs.rsp)).setRip (s.rip + 4) := by
  change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,
    show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]

theorem effect6 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 6 s = (s.setReg .q .rcx (s.mem.readSize .q s.regs.rsi)).setRip (s.rip + 3) := by
  change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,
    show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]

theorem effect7 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 7 s = (s.setReg .q .r8 (0)).setRip (s.rip + 7) := by
  change step ⟨.mov .q (.reg .r8) (.imm 0), 7⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,
    show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]

theorem effect8 (d : Relocation) (s : Cpu) (live : s.ms = none) :
    execute d 8 s = (s.setReg .q .r9 (64)).setRip (s.rip + 7) := by
  change step ⟨.mov .q (.reg .r9) (.imm 64), 7⟩ s = _
  simp [step,Cpu.stopped,Op.lockIllegal,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.readMem,
    Cpu.getReg,Cpu.writeOperand,Regs.get,Value.trunc,Size.mask,Ea.addr,Ea.offset,
    show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]

theorem setup (pc4 : t.rip = b+17) (live4 : t.ms = none)
    (code : codeAt b d t.mem) (sp : t.regs.rsp = q.pack)
    (slot : t.mem.readSize .q (q.pack+32#64) = q.slot) (block : t.mem.readSize .q q.pack = x)
    (bound : t.mem.readSize .q q.slot = n) :
    ∃ u, Segment b d q 4 t 9 u ∧ Inv b x n u u 64 ∧ u.mem = t.mem ∧ u.regs.rsp = q.pack ∧
      u.regs.rsi = q.slot ∧ u.regs.rax = t.regs.rax ∧ saved t u := by
  have seg4 : Segment b d q 4 t 4 t := .start
  have mem4 : t.mem = t.mem := rfl
  have f4 : Fetched b d q 4 t := fetch_step 4 (by decide) pc4 live4 code (by
      change operands ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 32}), 5⟩ t = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,sp,show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
      rfl)
  let s5 := execute d 4 t
  have seg5 : Segment b d q 4 t 5 s5 := .snoc seg4 f4
  have ef4 := effect4 d t live4
  have pc5 : s5.rip = b + 22 := by simp [s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,pc4,BitVec.add_assoc]
  have mem5 : s5.mem = t.mem := by simp [s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound]
  have live5 : s5.ms = none := by simp [s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,live4]
  have sp5 : s5.regs.rsp = q.pack := by simp [s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound]
  have f5 : Fetched b d q 5 s5 := fetch_step 5 (by decide) pc5 live5 (by rw [mem5];exact code) (by
      change operands ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ s5 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,sp5,show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
      rfl)
  let s6 := execute d 5 s5
  have seg6 : Segment b d q 4 t 6 s6 := .snoc seg5 f5
  have ef5 := effect5 d s5 live5
  have pc6 : s6.rip = b + 26 := by simp [s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,pc4,BitVec.add_assoc]
  have mem6 : s6.mem = t.mem := by simp [s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound]
  have live6 : s6.ms = none := by simp [s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,live4]
  have ptr6 : s6.regs.rsi = q.slot := by simp [s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound]
  have f6 : Fetched b d q 6 s6 := fetch_step 6 (by decide) pc6 live6 (by rw [mem6];exact code) (by
      change operands ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ s6 = _
      simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
        Ea.addr,Ea.offset,Regs.get,ptr6,show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
      rfl)
  let s7 := execute d 6 s6
  have seg7 : Segment b d q 4 t 7 s7 := .snoc seg6 f6
  have ef6 := effect6 d s6 live6
  have pc7 : s7.rip = b + 29 := by simp [s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,pc4,BitVec.add_assoc]
  have mem7 : s7.mem = t.mem := by simp [s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound]
  have live7 : s7.ms = none := by simp [s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,live4]
  have f7 : Fetched b d q 7 s7 := fetch_step 7 (by decide) pc7 live7 (by rw [mem7];exact code) rfl
  let s8 := execute d 7 s7
  have seg8 : Segment b d q 4 t 8 s8 := .snoc seg7 f7
  have ef7 := effect7 d s7 live7
  have pc8 : s8.rip = b + 36 := by simp [s8,ef7,s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,pc4,BitVec.add_assoc]
  have mem8 : s8.mem = t.mem := by simp [s8,ef7,s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound]
  have live8 : s8.ms = none := by simp [s8,ef7,s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,live4]
  have f8 : Fetched b d q 8 s8 := fetch_step 8 (by decide) pc8 live8 (by rw [mem8];exact code) rfl
  let s9 := execute d 8 s8
  have seg9 : Segment b d q 4 t 9 s9 := .snoc seg8 f8
  have ef8 := effect8 d s8 live8
  have pc9 : s9.rip = b + 43 := by simp [s9,ef8,s8,ef7,s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,pc4,BitVec.add_assoc]
  have mem9 : s9.mem = t.mem := by simp [s9,ef8,s8,ef7,s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound]
  have live9 : s9.ms = none := by simp [s9,ef8,s8,ef7,s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,live4]
  refine ⟨s9,seg9,?_,mem9,?_,?_,?_,?_⟩
  · constructor <;> first | rfl | assumption | skip
    all_goals try simp [pending,residue_start,word,RandomBlock.word,s9,ef8,s8,ef7,s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,pc4,live4,BitVec.add_assoc]
  all_goals try simp [s9,ef8,s8,ef7,s7,ef6,s6,ef5,s5,ef4,Cpu.setRip,Cpu.setReg,Regs.set,Value.writeView,Value.trunc,Size.mask,show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes,sp,slot,block,bound,platformState]
  all_goals exact ⟨rfl,by intro i;interval_cases i <;> rfl⟩

end Libp2p.RandomBelow.X86_64
