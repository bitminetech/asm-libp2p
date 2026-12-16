import Proofs.OnStreamCloseX86_64Ready
import Proofs.ChunkTakeX86_64Book

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem keepHead (e : Boundary r b s q) (pending : ¬complete q) (h : Booked b s t q) :
    ∃ u, Segment r b t (partialHead b) u ∧ Done b s u q := by
  obtain ⟨live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,pt,ar,mem,ip,streamReg,ck⟩ := h
  rw [if_neg pending] at ip
  have im := loaded e (widen (updatedOk s q) (within e))
  have same : result b s q = updated s q := by
    unfold result reference
    rw [if_neg pending]
    rfl
  simp [read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc] at ip sp
  have can : canonical (b+137#64) = true := e.canonicalNext
  let path : List (Fin 44) := [34, 35]
  have all : Located b t path ∧ trace t path = partialHead b ∧
      (∀ o ∈ partialHead b, permits r o) ∧
      (roll t path).rip = b+137 ∧ (roll t path).ms = none ∧ (roll t path).mem = updated s q ∧ Kept s (roll t path) ∧ (roll t path).regs.rsp = slot s ∧ (roll t path).regs.rax = 0#64 := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,e.codeImage,e.entry,e.live,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,
      partialHead,im,live,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,sp,pt,ar,mem,ip,streamReg,ck,can,show Value.trunc .d 0#64 = 0#64 from rfl]
  obtain ⟨l,tr,ok,ip,v,mem,regs,sp,z⟩ := all
  refine ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),⟨ip,v,mem.trans same.symm,regs,sp,z,?_⟩⟩
  rw [mem]
  exact widen (updatedOk s q) (within e)

end Libp2p.ChunkTake.X86_64
