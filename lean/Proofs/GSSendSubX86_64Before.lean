import Proofs.GSSendSubX86_64Lengths
namespace Libp2p.GSSendSub.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




theorem saveBodyRun (e : Boundary r b s q)
    (h : Counting s t (b+44) 0 (topicSize q) (spills s)) :
    ∃ u, Segment r b t (saveBody b s) u ∧ Counting s u (b+72) (inner q) (bodySize q+1) (buffered s q) := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have st := widen (spilled s) (Q:=owned s q) (fun _ z => .inl z)
  have im := loaded e st
  have rd56 : peek (spills s) (s.regs.rsi+56) = inner q :=
    (kept (spilled s) (fun x h hs =>
      e.unaliased x (.inl hs) (requestRange (j:=56) (by decide) h))).trans e.fields.subscribe
  have allow56 := (e.request 56 (by decide) (by decide)).1
  have g56 := allow56
  have rd64 : peek (spills s) (s.regs.rsi+64) = flag (wants q) :=
    (kept (spilled s) (fun x h hs =>
      e.unaliased x (.inl hs) (requestRange (j:=64) (by decide) h))).trans e.fields.wantsBit
  have allow64 := (e.request 64 (by decide) (by decide)).1
  have g64 := allow64
  have rd72 : peek (spills s) (s.regs.rsi+72) = flag (sends q) :=
    (kept (spilled s) (fun x h hs =>
      e.unaliased x (.inl hs) (requestRange (j:=72) (by decide) h))).trans e.fields.sendsBit
  have allow72 := (e.request 72 (by decide) (by decide)).1
  have g72 := allow72
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,buffered,Kept] at ip live stk pt ar z d mem im rd56 rd64 rd72 g56 g64 g72 regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [12, 13, 14, 15, 16, 17, 18, 19]
  have all : Located b t path ∧ trace t path = saveBody b s ∧
      (∀ o ∈ saveBody b s, permits r o) ∧
      Counting s (roll t path) (b+72) (inner q) (bodySize q+1) (buffered s q) := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,pt,ar,z,d,mem,im,rd56,rd64,rd72,g56,g64,g72,bodySize,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,saveBody,Counting,buffered,saved,prepare,callEffect]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem reserveRun (e : Boundary r b s q) (h : Counting s t (b+85) 0 (rpc q).length (buffered s q)) :
    ∃ u, Segment r b t (reservePhase b s) u ∧ Args s u (b+56720) (b+103) (submitted b s q) := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have im := loaded e (widen (bufferOk s q) (inside s q))
  have im1 := loaded e (widen (firstStore s q) (inside s q))
  have im2 := loaded e (widen (preparedOk s q) (inside s q))
  have w1 := (e.request 16 (by decide) (by decide)).2
  have w2 := (e.request 24 (by decide) (by decide)).2
  have g1 := w1
  have g2 := w2
  have push := (e.stack _ (.inl rfl)).2
  have leaf := e.reservePC
  simp [word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,saved,prepare,rpc,sized,buffered,Kept] at d ip live stk mem regs pt ar im im1 im2 g1 g2 push leaf
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 94) := [24, 25, 26, 27]
  have all : Located b t path ∧ trace t path = reservePhase b s ∧
      (∀ o ∈ reservePhase b s, permits r o) ∧
      (roll t path).rip = b+56720 ∧ (roll t path).ms = none ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).mem = submitted b s q ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,regular,jump26,jump30,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,pt,ar,d,im,im1,im2,g1,g2,reservePhase,saved,prepare,rpc,sized,buffered,submitted,callEffect,push,leaf,show Value.trunc .d 4#64 = 4#64 from rfl,show Value.trunc .d 1#64 = 1#64 from rfl]
  obtain ⟨l,tr,ok,pc,lv,rg,st,me,pt,ar⟩ := all
  refine ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),pc,lv,rg,st,me,pt,ar,?_⟩
  unfold ret
  rw [st,me,submitted,write]
  exact readStored _ _ _

theorem beforeRun (e : Boundary r b s q) : ∃ t, Segment r b s (before b s q) t ∧ Args s t (b+56720) (b+103) (submitted b s q) := by
  obtain ⟨_,p,h⟩ := beginHeader e
  obtain ⟨_,p1,h1⟩ := innerLoop e (GSRpc.encoding (count q)) h (widen (spilled s) (fun _ z => .inl z))
  rw [innerEq q] at h1
  obtain ⟨_,p2,h2⟩ := saveBodyRun e h1
  obtain ⟨_,p3,h3⟩ := outerLoop e (GSRpc.encoding (inner q)) h2 (widen (bufferOk s q) (inside s q))
  rw [outerEq q] at h3
  obtain ⟨t,p4,g⟩ := reserveRun e h3
  exact ⟨t,(((p.append p1).append p2).append p3).append p4,g⟩


end Libp2p.GSSendSub.X86_64
