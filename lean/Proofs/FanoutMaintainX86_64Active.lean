import Proofs.FanoutMaintainX86_64Reset
import Proofs.FanoutMaintainX86_64Enter
import Proofs.FanoutMaintainChange

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

theorem beginIntake (e : Boundary rights c s) (h : Entered c s t) (now : ¬expired c.a.q) :
    ∃ u, Segment rights c.base t (intakeEvents c) u ∧ ScanAt c s u (c.base+120) c.a.q.degree ∧
      Inputs c.a (view u.mem).read64 (view u.mem).read32 (view u.mem).read8 := by
  have pc := h.ipAt
  rw [if_neg now] at pc
  have aipAt := pc
  have astack := h.stack
  have alive := h.live
  have apeers := h.peers
  have acolumn := h.column
  have atransfer := h.transfer
  have alist := h.list
  have loaded0 := loaded e h.frame
  let m := poke t.mem (c.frame-8) (c.base+120)
  have w : c.localWord (c.frame-8) := (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))))))
  have frame : Same c s m := Same.writeAt e h.frame (.inl w) _
  have saved : Slots c s (view m) c.a.q.degree := by
    unfold m
    rw [writeView]
    exact h.saved.temp e w (tempret c) _
  have fresh : Inputs c.a (view m).read64 (view m).read32 (view m).read8 := by
    exact (localUntouched (x := c.frame-8) e t.mem w (c.base+120)).inputs e.geometry h.fresh
  have link : peek m (c.frame-8) = (c.base+120) := localRead _ _ _
  have target := e.candidatesPC
  have wr := e.writes _ (.inl w)
  simp [word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,m] at aipAt astack alive apeers acolumn atransfer alist loaded0 link target wr
  let path : List (Fin 100) := [24]
  have run : Located c.base t path ∧ trace t path = intakeEvents c ∧ (∀ o ∈ intakeEvents c, permits rights o) := by
    simp [path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      intakeEvents,m,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,link,target,wr]
  let u := roll t path
  have mem : u.mem = m := by simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      intakeEvents,m,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,link,target,wr]
  refine ⟨u,run.2.1 ▸ run.1.run e.rightsCode (run.2.1.symm ▸ run.2.2),⟨⟨h.live,by rw [mem];exact frame,?_,
    by rw [mem];exact saved⟩,?_,?_,?_,?_,?_,?_,?_⟩,
    by rw [mem];exact fresh⟩
  · simpa [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      intakeEvents,m,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,link,target,wr] using h.keep
  all_goals simp [u,path,trace,Located,roll,
      effect,plus,load,store,callEffect,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,ret,read,write,permits,
      kept,destination,
      word,Call.frame,Call.rangePtr,Call.candidates,Call.shuffle,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,imageAt,ptr,arg,read,write,ret,
      intakeEvents,m,
      aipAt,astack,alive,apeers,acolumn,atransfer,alist,loaded0,link,target,wr]

theorem filterLive (e : Boundary rights c s) (h : Entered c s t) (now : ¬expired c.a.q) :
    ∃ u v, Segment rights c.base t (intakeEvents c) u ∧ ScanRun rights c (c.base+120) (intake c.a.q) u v ∧
      Filtered c s v := by
  obtain ⟨u,entry,atU,data⟩ := beginIntake e h now
  obtain ⟨v,run,atV,_,away,count,contents⟩ :=
    invokeScan e atU (.inr rfl) (.inr rfl) data.peers data.header.1
  exact ⟨u,v,entry,run,by
    constructor
    · simpa only [goal,if_neg now] using atV
    · exact Pending.active e.geometry data now away count contents⟩

end Libp2p.FanoutMaintain.X86_64
