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

theorem runcopyStep (e : Boundary r b s q) {a d v : Word} {x : Byte}
    (atpc : Held s t q (b+102) a d v) (st : Stable (owned s q) s.mem t.mem)
    (dw : Writable r s q d) (nz : v ≠ 0)
    (ar : Readable r s q a) (byte : s.mem.read a = x) :
    ∃ u, Segment r b t (copyStep b a d) u ∧ Held s u q (b+102) (a+1) (d+1) (v - 1) ∧
      u.mem = Mem.write t.mem d x ∧ Stable (owned s q) s.mem u.mem := by
  let path : List (Fin 40) := [28, 29, 30, 31, 32, 33, 34, 35]
  have im := loaded e st
  obtain ⟨pc,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,req,src,dst,output,cur,val⟩ := atpc
  have wh := byteStable st dw.1 x
  have im2 := loaded e wh
  have gw := dw.2
  have payload := (st a ar.1).trans byte
  have gr := ar.2
  have can : canonical (b + 102#64) = true := e.c102
  have trim : Value.trunc .d (x.setWidth 64) = x.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
    have h := x.isLt
    have eq := Nat.and_two_pow_sub_one_eq_mod (x.toNat) 32
    rw [show 2^32 - 1 = 4294967295 by decide, Nat.mod_eq_of_lt (show x.toNat < 2^32 by omega)] at eq
    rw [Nat.mod_eq_of_lt (show x.toNat < 2^64 by omega)]
    exact eq
  change v ≠ 0#64 at nz
  simp [ptr,input,out] at req dst output
  have all : ∀ delta jump : Val, 125#64 + jump = 102#64 →
      123#64 + (2#64 + jump) = 102#64 →
      Located b t path ∧ trace t path = copyStep b a d ∧
      (∀ o ∈ copyStep b a d, permits r o) ∧
      Held s (seq delta jump t path) q (b+102) (a+1) (d+1) (v - 1) ∧
      (seq delta jump t path).mem = Mem.write t.mem d x := by
    intro delta jump dj1 dj2
    simp [dj1,dj2,seq,path,copyStep,Held,word,address,Preserved,Kept,trace,Located,roll,ptr,arg,input,out,source,dest,Request.key,
      effect,effectWith,load,shiftLeft,shiftRight,cmp,branch,permits,observationAt,instructions,sites,offsets,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,read,write,BitVec.add_assoc,e.codeImage,e.entry,e.live,
      e.c22,e.c52,e.c62,e.c92,e.c102,e.c125,testSmall,OnStreamClose.X86_64.logic_e,
      ShellSize.X86_64.trunc_quad,im,pc,live,req,src,dst,output,cur,val,sp,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,im2,gw,payload,gr,nz,can,trim]
  have run := all (-30) (-23) (by decide +kernel) (by decide +kernel)
  rw [seq_back] at run
  obtain ⟨loc,tr,ok,held,mem⟩ := run
  exact ⟨_,tr ▸ loc.run e.code (tr.symm ▸ ok),held,mem,by rw [mem]; exact wh⟩


end Libp2p.PBBytes.X86_64
