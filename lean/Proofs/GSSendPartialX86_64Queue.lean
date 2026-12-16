import Proofs.GSSendPartialX86_64Parts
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




open GSRpc (code emit encoding emit_append)


theorem queueRun (e : Boundary r b s q) (res : Reserved b s q) (nz : place q ≠ 0) {d p : Word}
    (h : Loop d s t (b+213) p (bytes b s q)) :
    ∃ u, Segment r b t (queuePhase b s) u ∧ Args s u (b-48192) (b+235) (offered b s q) := by
  obtain ⟨⟨ip,live,regs,stk,ar,off,mem⟩,ev⟩ := h
  have st := thenWrite res.full (widen (bytesStable e.valid nz b s) (fun _ h => .inl (.inr (.inl h))))
  have im := fullImage e st
  have pt := (pointers e res).1
  have ar0 := (pointers e res).2
  have protectedStack := bytesStable e.valid nz b s

  have p0 : peek (bytes b s q) (slot s) = s.regs.rdi :=
    (kept protectedStack (fun x hx hs => e.disjoint x hs (stackRange (j:=8) (by decide) (by rw [slotEq] at hx; exact hx)))).trans pt
  have p1 : peek (bytes b s q) (slot s+8) = s.regs.rsi :=
    (kept protectedStack (fun x hx hs => e.disjoint x hs (stackRange (j:=16) (by decide) (by rw [slotEq,BitVec.add_assoc] at hx;exact hx)))).trans ar0
  have ga := (e.stack _ (.inr (.inl rfl))).1
  have gb := (e.stack _ (.inr (.inr rfl))).1
  have peer := peerAfter e res nz
  have rd := (e.request 40 (by decide) (by decide)).1
  have wr := (e.request 8 (by decide) (by decide)).2
  have imFilled := fullImage e (thenWrite res.full (widen (fillStable e.valid nz b s) (workInside s q)))
  rw [fillEq] at imFilled
  have g1 := rd
  have g2 := wr
  have push := (e.stack _ (.inl rfl)).2
  have leaf := e.publishPC
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,atPayload,GSSendPartial.address,offered,fillEq,Kept] at ip live stk mem regs ar p0 p1 ga gb peer g1 g2 im imFilled push leaf
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 66) := [58, 59, 60, 61, 62]
  have all : Located b t path ∧ trace t path = queuePhase b s ∧
      (∀ o ∈ queuePhase b s, permits r o) ∧
      (roll t path).rip = b-48192 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = offered b s q ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,ar,p0,p1,ga,gb,peer,g1,g2,im,imFilled,queuePhase,offered,fillEq,push,leaf,callEffect]
  obtain ⟨l,tr,ok,pc,lv,rg,st,me,pt,ar⟩ := all
  refine ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),pc,lv,rg,st,me,pt,ar,?_⟩
  unfold ret
  rw [st,me,offered,write]
  exact readStored _ _ _

end Libp2p.GSSendPartial.X86_64
