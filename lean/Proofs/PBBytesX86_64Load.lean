import Proofs.PBBytesX86_64Memory
namespace Libp2p.PBBytes.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 45000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}

theorem runload0 (e : Boundary r b s q) {a d v : Word}
    (atpc : Held s t q (b+58) a d v) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (load0 b s) u ∧ Held s u q (b+62) a d q.value ∧
      u.mem = t.mem ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 40) := [16]
  have im := loaded e st
  obtain ⟨pc,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,req,src,dst,output,cur,val⟩ := atpc
  have len := sizeValue e st
  have gr := e.size
  simp [ptr,input,out] at req dst output len gr
  have all : Located b t path ∧ trace t path = load0 b s ∧
      (∀ o ∈ load0 b s, permits r o) ∧
      Held s (roll t path) q (b+62) a d q.value ∧
      (roll t path).mem = t.mem := by
    simp [path,load0,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      effect,effectWith,load,shiftLeft,shiftRight,cmp,branch,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      e.c22,e.c52,e.c62,e.c92,e.c102,e.c125,testSmall,OnStreamClose.X86_64.logic_e,
      ShellSize.X86_64.trunc_quad,im,pc,live,req,src,dst,output,cur,val,sp,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,len,gr]
  obtain ⟨loc,tr,ok,held,mem⟩ := all
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held,mem,by rw [mem]; exact st⟩

theorem runload1 (e : Boundary r b s q) {a d v : Word}
    (atpc : Held s t q (b+98) a d v) (st : Stable (owned s q) s.mem t.mem) :
    ∃ u, Segment r b t (load1 b s) u ∧ Held s u q (b+102) a d q.value ∧
      u.mem = t.mem ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 40) := [27]
  have im := loaded e st
  obtain ⟨pc,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,req,src,dst,output,cur,val⟩ := atpc
  have len := sizeValue e st
  have gr := e.size
  simp [ptr,input,out] at req dst output len gr
  have all : Located b t path ∧ trace t path = load1 b s ∧
      (∀ o ∈ load1 b s, permits r o) ∧
      Held s (roll t path) q (b+102) a d q.value ∧
      (roll t path).mem = t.mem := by
    simp [path,load1,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      effect,effectWith,load,shiftLeft,shiftRight,cmp,branch,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      e.c22,e.c52,e.c62,e.c92,e.c102,e.c125,testSmall,OnStreamClose.X86_64.logic_e,
      ShellSize.X86_64.trunc_quad,im,pc,live,req,src,dst,output,cur,val,sp,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,len,gr]
  obtain ⟨loc,tr,ok,held,mem⟩ := all
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held,mem,by rw [mem]; exact st⟩

end Libp2p.PBBytes.X86_64
