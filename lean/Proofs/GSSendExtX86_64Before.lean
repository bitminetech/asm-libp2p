import Proofs.GSSendExtX86_64Init
namespace Libp2p.GSSendExt.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem reserveRun (e : Boundary r b s q) (h : Start s t (b+25)) :
    ∃ u, Segment r b t (reservePhase b s) u ∧ Args s u (b+9008) (b+48) (submitted b s) := by
  obtain ⟨⟨ip,live,regs,stk,mem⟩,pt,ar⟩ := h
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))
  have im1 := loaded e (widen (firstStore s) (inside s q))
  have im2 := loaded e (widen (preparedOk s) (inside s q))
  have w1 := (e.request 16 (by decide) (by decide)).2
  have w2 := (e.request 24 (by decide) (by decide)).2
  have g1 := w1
  have g2 := w2
  have push := (e.stack _ (.inl rfl)).2
  have leaf := e.reservePC
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,saved,prepare,four,Kept] at ip live stk mem regs pt ar im im1 im2 g1 g2 push leaf
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 27) := [6, 7, 8, 9, 10]
  have all : Located b t path ∧ trace t path = reservePhase b s ∧
      (∀ o ∈ reservePhase b s, permits r o) ∧
      (roll t path).rip = b+9008 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = submitted b s ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,pt,ar,im,im1,im2,g1,g2,reservePhase,saved,prepare,four,submitted,callEffect,push,leaf,show Value.trunc .d 4#64 = 4#64 from rfl,show Value.trunc .d 3#64 = 3#64 from rfl]
  obtain ⟨l,tr,ok,pc,lv,rg,st,me,pt,ar⟩ := all
  refine ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),pc,lv,rg,st,me,pt,ar,?_⟩
  unfold ret
  rw [st,me,submitted,write]
  exact readStored _ _ _

end Libp2p.GSSendExt.X86_64
