import Proofs.RandomBelowX86_64Setup
import Proofs.RandomBelowStore

namespace Libp2p.RandomBelow.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

private theorem mask64 (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

set_option linter.unusedSimpArgs false in
theorem unreserve (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s
    t.regs = {s.regs with rsp := s.regs.rsp + 40} ∧ t.mem = s.mem ∧ t.rip = s.rip + 4 ∧
    t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Flags.fromResult, Flags.add, Flags.addResult, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, mask64, platformState]

set_option linter.unusedSimpArgs false in
theorem leave (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let t := step ⟨.ret,1⟩ s
    t.regs = {s.regs with rsp := s.regs.rsp + 8} ∧ t.mem = s.mem ∧
    t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
    target, Value.writeView, platformState]

set_option linter.unusedSimpArgs false in
theorem store (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8), 3⟩ s
    t.regs = s.regs ∧ t.mem = s.mem.writeSize .q s.regs.rsi s.regs.r8 ∧
    t.rip = s.rip + 3 ∧ t.ms = none ∧ platformState t = platformState s := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, mask64, Regs.get, platformState]

theorem epilogue (e : Entry b d r s) (pc : t.rip = b + 75) (live : t.ms = none)
    (code : codeAt b d t.mem) (sp : t.regs.rsp = (buffers b d r s).pack)
    (slot : t.regs.rsi = (buffers b d r s).slot)
    (rem : t.regs.r8 = index (buffers b d r s) (byteView s.mem))
    (returnAddress : (byteView t.mem).read64 ((buffers b d r s).pack+40) = returningTo s) :
    ∃ out, Segment b d (buffers b d r s) 19 t 22 out ∧
      byteView out.mem = (byteView t.mem).write64 (buffers b d r s).slot
        (index (buffers b d r s) (byteView s.mem)) ∧
      out.regs = {t.regs with rsp := s.regs.rsp + 8} ∧ out.rip = returningTo s ∧
      out.ms = none ∧ platformState out = platformState t := by
  let q := buffers b d r s
  let u := execute d 19 t
  have f : Fetched b d q 19 t := fetch_step 19 (by decide) pc live code (by
    change operands ⟨.mov .q (.mem {base := some .rsi}) (.reg .r8), 3⟩ t = _
    simp only [operands,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      Ea.addr,Ea.offset,Regs.get,slot,show ∀ x : Val, x + 0 = x by intro x; exact BitVec.add_zero x]
    rfl)
  obtain ⟨regs,mem,p,l,plat⟩ := store t live
  have ur : u.regs = t.regs := regs
  have um : byteView u.mem = (byteView t.mem).write64 q.slot (index q (byteView s.mem)) :=
    (congrArg byteView mem).trans (by rw [byteView_write64,slot,rem])
  have up : u.rip = b+78 := p.trans (by rw [pc,BitVec.add_assoc]; rfl)
  have uc := preserveText b d _ u.mem code (by rw [um];exact e.valid.afterText _ _)
  have g : Fetched b d q 20 u := fetch_step 20 (by decide) up l uc rfl
  let a := execute d 20 u
  obtain ⟨rs,mm,ip,ms,plt⟩ := unreserve u l
  have ar : a.regs = {u.regs with rsp := u.regs.rsp + 40} := rs
  have am : a.mem = u.mem := mm
  have asp : a.regs.rsp = s.regs.rsp := by
    rw [ar,ur];change t.regs.rsp+40 = _
    rw [sp];exact BitVec.sub_add_cancel _ _
  have link : a.mem.readSize .q a.regs.rsp = returningTo s := by
    rw [byteView_read64,am,um,asp,show s.regs.rsp = q.pack+40 from (BitVec.sub_add_cancel _ _).symm]
    exact (e.valid.afterWord _ _ 40 (by decide : 40+8 ≤ 48)).trans returnAddress
  have h : Fetched b d q 21 a := fetch_step 21 (by decide)
    (ip.trans (by rw [up,BitVec.add_assoc];rfl)) ms (by rw [am]; exact uc) (by
      change some [Crypto.ARM64.Imported.DataAccess.mk false a.regs.rsp 8] = _
      rw [asp]
      change _ = some [Crypto.ARM64.Imported.DataAccess.mk false (s.regs.rsp - 40 + 40) 8]
      rw [BitVec.sub_add_cancel])
  obtain ⟨regs',mem',ip',ms',plat'⟩ := leave a ms (by rw [link];exact e.returnCanonical)
  refine ⟨_,.snoc (.snoc (.snoc .start f) g) h,
    (congrArg byteView (mem'.trans am)).trans um,regs'.trans ?_,ip'.trans link,ms',
    plat'.trans (plt.trans plat)⟩
  rw [asp,ar,ur]

end Libp2p.RandomBelow.X86_64
