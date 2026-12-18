import Proofs.RandomBlockX86_64Jump
import Proofs.RandomBlockBounds
import Proofs.RandomBlockX86_64Grants

namespace Libp2p.RandomBlock.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 platformState savedReg)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

variable {b : Val} {d : Relocation} {s t : Cpu}

private theorem mask64 (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

theorem decoded (d : Relocation) (i : Nat) (h : i < offsets.length) :
    decode ((image d).drop offsets[i]!) = some (instructions d)[i]! := by
  have map := congrArg (fun l : List (Option Instr) => l[i]?) (image_decode d)
  have fit : i < (instructions d).length := h
  simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem?_eq_getElem fit,
    Option.map_some] at map
  simpa only [getElem!_pos, h, fit] using Option.some.inj map
set_option linter.unusedSimpArgs false in
theorem unreserve (s : Cpu) (live : s.ms = none) :
    let t := step ⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩ s
    t.regs = {s.regs with rsp := s.regs.rsp + 72} ∧ t.mem = s.mem ∧ t.rip = s.rip + 4 ∧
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

theorem epilogue (e : Entry b d s) (pc : t.rip = b + 90) (live : t.ms = none)
    (sp : t.regs.rsp = (buffers b d s).pack)
    (returnAddress : t.mem.readSize .q s.regs.rsp = returningTo s)
    (frame : Frame (buffers b d s) s.mem.read t.mem.read) :
    ∃ out, Segment b d (buffers b d s) 18 t 20 out ∧ out.mem = t.mem ∧
      out.regs = {t.regs with rsp := s.regs.rsp + 8} ∧ out.rip = returningTo s ∧
      out.ms = none ∧ platformState out = platformState t := by
  have code : codeAt b d t.mem := by
    intro j hj
    have g := e.valid.codeAt j hj
    exact (frame _ g.1 g.2 (e.valid.away e.valid.wrapper e.valid.inputText j hj)).trans (e.code j hj)
  have f : Fetched b d (buffers b d s) 18 t :=
    ⟨by decide,pc,live,code,decoded _ _ (by decide),rfl⟩
  let a := step ⟨.bin .add .q (.reg .rsp) (.imm 72),4⟩ t
  obtain ⟨regs,mem,p,l,plat⟩ := unreserve t live
  have rsp : a.regs.rsp = s.regs.rsp := by
    refine (congrArg (·.rsp) regs).trans ?_
    change t.regs.rsp + 72 = _
    rw [sp]
    exact BitVec.sub_add_cancel _ _
  have aMem : a.mem = t.mem := mem
  have link : a.mem.readSize .q a.regs.rsp = returningTo s := by rw [aMem,rsp,returnAddress]
  have r : Fetched b d (buffers b d s) 19 a := by
    refine ⟨by decide,p.trans ?_,l,?_,decoded _ _ (by decide),?_⟩
    · rw [pc,BitVec.add_assoc]; rfl
    · rw [aMem]; exact code
    · change some [Crypto.ARM64.Imported.DataAccess.mk false a.regs.rsp 8] = _
      rw [rsp]
      change _ = some [Crypto.ARM64.Imported.DataAccess.mk false (s.regs.rsp - 72 + 72) 8]
      rw [BitVec.sub_add_cancel]
  obtain ⟨rs,m,ip,ms,plt⟩ := leave a l (by rw [link]; exact e.returnCanonical)
  refine ⟨_, .snoc (.snoc .start f) r,m.trans mem,rs.trans ?_,ip.trans link,ms,plt.trans plat⟩
  rw [rsp]
  have eq : a.regs = {t.regs with rsp := t.regs.rsp + 72} := regs
  rw [eq]


end Libp2p.RandomBlock.X86_64
