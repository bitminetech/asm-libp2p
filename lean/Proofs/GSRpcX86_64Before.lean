import Proofs.GSRpcX86_64Lengths
namespace Libp2p.GSRpc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def buffered (s : Cpu) (q : Request) := poke (spills s) (s.regs.rsi+32) (body q)
theorem bufferedOk (s : Cpu) (q : Request) : Stable (owned s q) s.mem (buffered s q) :=
  changed (widen (spilled s) (fun _ z => .inl z)) _ _
    (fun _ z => .inr (.inr (requestRange (j:=32) (by decide) z)))

theorem saveBodyRun (e : Boundary r b s q)
    (h : Counting s t (b+37) 0 (body q) (spills s)) :
    ∃ u, Segment r b t (saveBody b s) u ∧ Counting s u (b+44) (body q) (body q) (buffered s q) := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have st := widen (spilled s) (Q:=owned s q) (fun _ z => .inl z)
  have im := loaded e st
  have st1 := changed st (s.regs.rsi+32) (body q) (fun _ z => .inr (.inr (requestRange (j:=32) (by decide) z)))
  have im1 := loaded e st1
  have allow := (e.request 32 (by decide) (by decide)).2
  have grant := allow
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,buffered,Kept] at ip live stk pt ar z d mem im im1 grant regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [10, 11]
  have all : Located b t path ∧ trace t path = saveBody b s ∧
      (∀ o ∈ saveBody b s, permits r o) ∧
      Counting s (roll t path) (b+44) (body q) (body q) (buffered s q) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,pt,ar,z,d,mem,im,im1,grant,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,saveBody,Counting,buffered,saved,prepare,callEffect]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem reserveRun (e : Boundary r b s q)
    (h : Counting s t (b+57) 0 (word (total q)) (buffered s q)) :
    ∃ u, Segment r b t (reserve b s) u ∧ Args b s u q := by
  obtain ⟨ip,live,regs,stk,pt,ar,z,d,mem⟩ := h
  have st := bufferedOk s q
  have im := loaded e st
  have st1 := changed st (s.regs.rsi+8) (word (total q)) (fun _ z => .inr (.inr (requestRange (j:=8) (by decide) z)))
  have im1 := loaded e st1
  have allow := (e.request 8 (by decide) (by decide)).2
  have grant := allow
  have push := (e.stack _ (.inl rfl)).2
  have leaf := e.canonicalLeaf
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,buffered,Kept] at ip live stk pt ar z d mem im im1 grant push leaf regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [16, 17]
  have all : Located b t path ∧ trace t path = reserve b s ∧
      (∀ o ∈ reserve b s, permits r o) ∧
      (roll t path).rip = b-2368 ∧ (roll t path).ms = none ∧ (roll t path).mem = saved b s q ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = frame s ∧ (roll t path).regs.rdi = s.regs.rdi ∧ (roll t path).regs.rsi = s.regs.rsi := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,pt,ar,z,d,mem,im,im1,grant,push,leaf,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,reserve,Counting,buffered,saved,prepare,callEffect]
  obtain ⟨l,tr,ok,c,j,w,k,o,p,y⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),c,j,w,k,o,p,y⟩

theorem beforeRun (e : Boundary r b s q) : ∃ t, Segment r b s (before b s q) t ∧ Args b s t q := by
  obtain ⟨_,p,h⟩ := beginHeader e
  obtain ⟨_,p1,h1⟩ := innerLoop e (encoding q.length) h (widen (spilled s) (fun _ z => .inl z))
  rw [bodyEq e.valid] at h1
  obtain ⟨_,p2,h2⟩ := saveBodyRun e h1
  obtain ⟨_,p3,h3⟩ := outerLoop e (encoding (body q)) h2 (bufferedOk s q)
  rw [totalEq] at h3
  obtain ⟨t,p4,g⟩ := reserveRun e h3
  exact ⟨t,(((p.append p1).append p2).append p3).append p4,g⟩

end Libp2p.GSRpc.X86_64
