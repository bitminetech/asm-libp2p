import Proofs.GSRpcX86_64Resume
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




theorem checkChunkRun (e : Boundary r b s q) (h : Returned b s t q) :
    ∃ u, Segment r b t (checkChunk b s) u ∧ Ready s u (if chunk q = 0 then b+191 else b+79) (chunk q) (allocated b s q) := by
  obtain ⟨ip,live,regs,stk,mem⟩ := h
  have st := allocatedOk e
  have im := loaded e st
  have slotValue := (pointers e).2
  have reqValue := receipt e
  have rr := (e.request 0 (by decide) (by decide)).1
  have g0 := (e.stack _ (.inr (.inr rfl))).1
  have can := e.c191
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk mem im slotValue reqValue g0 rr can regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [18, 19, 20, 21]
  have all : Located b t path ∧ trace t path = checkChunk b s ∧
      (∀ o ∈ checkChunk b s, permits r o) ∧
      Ready s (roll t path) (if chunk q = 0 then b+191 else b+79) (chunk q) (allocated b s q) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,mem,im,slotValue,reqValue,g0,rr,can,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,Ready,Writing,origin,start,checkChunk,BitVec.add_comm (chunk q + 24)]
    all_goals split <;> simp_all
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

theorem prepareWriteRun (e : Boundary r b s q) (h : Ready s t (b+79) (chunk q) (allocated b s q)) :
    ∃ u, Segment r b t (prepareWrite b s) u ∧ Writing s u (b+94) (origin s q) (body q) (allocated b s q) := by
  obtain ⟨ip,live,regs,stk,ar,z,mem⟩ := h
  have st := allocatedOk e
  have im := loaded e st
  have slotValue := (pointers e).1
  have reqValue := bodyRead e
  have rr := (e.request 32 (by decide) (by decide)).1
  have g0 := (e.stack _ (.inr (.inl rfl))).1
  have can := e.c191
  simp [word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,Kept] at ip live stk ar z mem im slotValue reqValue g0 rr can regs
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  let path : List (Fin 57) := [22, 23, 24, 25]
  have all : Located b t path ∧ trace t path = prepareWrite b s ∧
      (∀ o ∈ prepareWrite b s, permits r o) ∧
      Writing s (roll t path) (b+94) (origin s q) (body q) (allocated b s q) := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,shiftLeft,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,read,write,slot,
      ip,live,stk,ar,z,mem,im,slotValue,reqValue,g0,rr,can,Kept,k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,Ready,Writing,origin,start,prepareWrite,BitVec.add_comm (chunk q + 24)]
    rw [← BitVec.add_assoc,BitVec.add_comm _ s.regs.rdi]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.GSRpc.X86_64
