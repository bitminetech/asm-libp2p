import Proofs.PBBytesX86_64Back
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

theorem runmore0 (e : Boundary r b s q) {a d v : Word}
    (atpc : Held s t q (b+22) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dw : Writable r s q d) (br : ¬v.toNat < 128) :
    ∃ u, Segment r b t (more0 b d) u ∧ Held s u q (b+22) a (d+1) (v >>> 7) ∧
      u.mem = Mem.write t.mem d ((v ||| 128).truncate 8) ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 40) := [6, 7, 8, 9, 10, 11, 12, 13]
  have im := loaded e st
  obtain ⟨pc,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,req,src,dst,output,cur,val⟩ := atpc
  have wh := byteStable st dw.1 ((v ||| 128).truncate 8)
  have im2 := loaded e wh
  have gw := dw.2
  have can : canonical (b + 22#64) = true := e.c22
  simp [BitVec.truncate] at im2
  simp [ptr,input,out] at req dst output
  have all : ∀ delta jump : Val, 52#64 + delta = 22#64 →
      50#64 + (2#64 + delta) = 22#64 →
      Located b t path ∧ trace t path = more0 b d ∧
      (∀ o ∈ more0 b d, permits r o) ∧
      Held s (seq delta jump t path) q (b+22) a (d+1) (v >>> 7) ∧
      (seq delta jump t path).mem = Mem.write t.mem d ((v ||| 128).truncate 8) := by
    intro delta jump dj1 dj2
    simp [dj1,dj2,seq,path,more0,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      effect,effectWith,load,shiftLeft,shiftRight,cmp,branch,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      e.c22,e.c52,e.c62,e.c92,e.c102,e.c125,testSmall,OnStreamClose.X86_64.logic_e,
      ShellSize.X86_64.trunc_quad,im,pc,live,req,src,dst,output,cur,val,sp,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,im2,gw,br,can]
  have run := all (-30) (-23) (by decide +kernel) (by decide +kernel)
  rw [seq_back] at run
  obtain ⟨loc,tr,ok,held,mem⟩ := run
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held,mem,by rw [mem]; exact wh⟩

theorem runmore1 (e : Boundary r b s q) {a d v : Word}
    (atpc : Held s t q (b+62) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dw : Writable r s q d) (br : ¬v.toNat < 128) :
    ∃ u, Segment r b t (more1 b d) u ∧ Held s u q (b+62) a (d+1) (v >>> 7) ∧
      u.mem = Mem.write t.mem d ((v ||| 128).truncate 8) ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 40) := [17, 18, 19, 20, 21, 22, 23, 24]
  have im := loaded e st
  obtain ⟨pc,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,req,src,dst,output,cur,val⟩ := atpc
  have wh := byteStable st dw.1 ((v ||| 128).truncate 8)
  have im2 := loaded e wh
  have gw := dw.2
  have can : canonical (b + 62#64) = true := e.c62
  simp [BitVec.truncate] at im2
  simp [ptr,input,out] at req dst output
  have all : ∀ delta jump : Val, 92#64 + delta = 62#64 →
      90#64 + (2#64 + delta) = 62#64 →
      Located b t path ∧ trace t path = more1 b d ∧
      (∀ o ∈ more1 b d, permits r o) ∧
      Held s (seq delta jump t path) q (b+62) a (d+1) (v >>> 7) ∧
      (seq delta jump t path).mem = Mem.write t.mem d ((v ||| 128).truncate 8) := by
    intro delta jump dj1 dj2
    simp [dj1,dj2,seq,path,more1,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      effect,effectWith,load,shiftLeft,shiftRight,cmp,branch,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      e.c22,e.c52,e.c62,e.c92,e.c102,e.c125,testSmall,OnStreamClose.X86_64.logic_e,
      ShellSize.X86_64.trunc_quad,im,pc,live,req,src,dst,output,cur,val,sp,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,im2,gw,br,can]
  have run := all (-30) (-23) (by decide +kernel) (by decide +kernel)
  rw [seq_back] at run
  obtain ⟨loc,tr,ok,held,mem⟩ := run
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held,mem,by rw [mem]; exact wh⟩


end Libp2p.PBBytes.X86_64
