import Proofs.SeenAddX86_64Start
namespace Libp2p.SeenAdd.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

def tailPath : List (Fin 58) := [55, 56, 57]

theorem restore (e : Boundary r b s q) (d : Live s t (b+240))
    (h : Stable (owned s q) s.mem t.mem) :
    ∃ u, Part r b s q tailPath t u ∧ Preserved s u ∧ u.regs.rax = 0 ∧ u.mem = t.mem := by
  have im := loaded e h
  have link := h.read (p:=s.regs.rsp) (fun _ a w => (e.separate _ w).2.2 a)
  have canonical := e.canonicalRet
  unfold ret at canonical
  have regs := d.regs
  unfold Kept at regs
  have test : Located b t tailPath ∧
      trace t tailPath = tailPath.map (event b s q) ∧
      (∀ o ∈ tailPath.map (event b s q), permits r o) ∧
      Preserved s (roll t tailPath) ∧ (roll t tailPath).regs.rax = 0 ∧ (roll t tailPath).mem = t.mem := by
    simp [tailPath,Preserved,d.pc,d.running,d.sp,regs,frame,im,link,canonical,e.returnR,
      OnStreamClose.X86_64.zero,BitVec.sub_add_cancel,
      show s.regs.rsp - 40#64 + 48#64 = s.regs.rsp + 8#64 by bv_omega,
      show Value.trunc .d 0#64 = 0#64 by decide,event,trace,Located,roll,effect,Kept,load,store,callEffect,permits,
      observationAt,instructions,sites,offsets,OnStreamClose.X86_64.branch,OnStreamClose.X86_64.cmp,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      OnStreamClose.X86_64.logic_ne,OnStreamClose.X86_64.logic_e,ShellSize.X86_64.trunc_quad]
  obtain ⟨loc,tr,ok,rest⟩ := test
  refine ⟨roll t tailPath,?_,rest⟩
  unfold Part
  rw [← tr]
  exact loc.run e.code (tr.symm ▸ ok)

end Libp2p.SeenAdd.X86_64
