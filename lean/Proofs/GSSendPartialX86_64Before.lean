import Proofs.GSSendPartialX86_64Measure
import Proofs.GSSendPartialX86_64Lengths
namespace Libp2p.GSSendPartial.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem reserveRun (e : Boundary r b s q) {desc : Word} (h : Counting desc s t (b+62) 0 (rpc q).length (buffered s q)) :
    ∃ u, Segment r b t (reservePhase b s) u ∧ Args s u (b+8896) (b+85) (submitted b s q) := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have savedArg : peek (buffered s q) (slot s+8) = s.regs.rsi := by
    unfold buffered spills
    refine (freshWord (x:=slot s+8) (y:=slot s+16) (eventPtr s) ?_).trans (readStored _ _ _)
    exact fun _ h => apart (p:=slot s) (i:=8) (j:=16) (by decide) (by decide) (by decide) h
  have rd := (e.stack _ (.inr (.inr rfl))).1
  have im := loaded e (widen (bufferOk s q) (inside s q))
  have im1 := loaded e (widen (firstStore s q) (inside s q))
  have im2 := loaded e (widen (preparedOk s q) (inside s q))
  have w1 := (e.request 16 (by decide) (by decide)).2
  have w2 := (e.request 24 (by decide) (by decide)).2
  have g1 := w1
  have g2 := w2
  have push := (e.stack _ (.inl rfl)).2
  have leaf := e.reservePC
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,saved,prepare,rpc,sized,buffered,Kept] at savedArg rd d ip live stk mem regs pt ar im im1 im2 g1 g2 push leaf
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [17, 18, 19, 20, 21]
  have all : Located b t path ∧ trace t path = reservePhase b s ∧
      (∀ o ∈ reservePhase b s, permits r o) ∧
      (roll t path).rip = b+8896 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = submitted b s q ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,pt,ar,d,im,im1,im2,g1,g2,savedArg,rd,reservePhase,saved,prepare,rpc,sized,buffered,submitted,callEffect,push,leaf,show Value.trunc .d 4#64 = 4#64 from rfl,show Value.trunc .d 10#64 = 10#64 from rfl]
  obtain ⟨l,tr,ok,pc,lv,rg,st,me,pt,ar⟩ := all
  refine ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),pc,lv,rg,st,me,pt,ar,?_⟩
  unfold ret
  rw [st,me,submitted,write]
  exact readStored _ _ _

theorem beforeRun (e : Boundary r b s q) : ∃ t, Segment r b s (before b s q) t ∧ Args s t (b+8896) (b+85) (submitted b s q) := by
  obtain ⟨_,p,h⟩ := beginHeader e
  obtain ⟨_,_,p1,h1⟩ := measureRun e q.parts h (startRoom e.valid _) e.fields.desc
  simp only [show (0 : Word) = 0#64 from rfl,BitVec.zero_add] at h1
  obtain ⟨u,p2,h2⟩ := reserveRun e h1
  exact ⟨u,(p.append p1).append p2,h2⟩

end Libp2p.GSSendPartial.X86_64
