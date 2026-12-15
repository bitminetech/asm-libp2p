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


theorem finish (e : Boundary r b s q) {a d : Word}
    (ht : Held s t q (b+102) a d 0) (st : Stable (owned s q) s.mem t.mem)
    (dist : d - dest (input s) q = word q.total) :
    ∃ u, Segment r b t (finishTrace b s) u ∧ Preserved s u ∧ u.regs.rax = 0 ∧
      u.mem = write t.mem (out s) (word q.total) ∧ Footprint s u q := by
  let path : List (Fin 40) := [28,29,36,37,38,39]
  have wh : Stable (owned s q) s.mem (write t.mem (out s) (word q.total)) :=
    st.word (fun _ h => .inr h)
  have im2 := loaded e wh
  have im := loaded e st
  obtain ⟨pc,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,req,src,dst,output,cur,val⟩ := ht

  have retEq : (write t.mem (out s) (word q.total)).readSize .q s.regs.rsp = ret s :=
    wh.read (fun _ h o => (e.separate _ o).2.1 h)
  have cr := e.canonicalRet
  have can : canonical (b + 125#64) = true := e.c125
  have gw := e.lengthW
  simp [ptr,input,out,ret,word,write,dest,address] at req dst output retEq cr im2 gw dist
  have all : Located b t path ∧ trace t path = finishTrace b s ∧
      (∀ o ∈ finishTrace b s, permits r o) ∧
      Preserved s (roll t path) ∧ (roll t path).regs.rax = 0 ∧
      (roll t path).mem = write t.mem (out s) (word q.total) := by
    simp [path,finishTrace,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      effect,effectWith,load,shiftLeft,shiftRight,cmp,branch,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      e.c22,e.c52,e.c62,e.c92,e.c102,e.c125,testSmall,OnStreamClose.X86_64.logic_e,
      ShellSize.X86_64.trunc_quad,im,pc,live,req,src,dst,output,cur,val,sp,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,im2,gw,dist,retEq,cr,can,zero,e.readReturn,(show Value.trunc .d 0#64 = 0#64 by decide)]
  obtain ⟨loc,tr,ok,abi,zero,mem⟩ := all
  refine ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),abi,zero,mem,?_⟩
  unfold Footprint
  rw [mem]
  exact wh

end Libp2p.PBBytes.X86_64
