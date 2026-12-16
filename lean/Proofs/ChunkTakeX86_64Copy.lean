import Proofs.OnStreamCloseX86_64Ready
import Proofs.ChunkTakeX86_64Start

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



theorem one (e : Boundary r b s q) {x y v : Word} {c : Byte}
    (h : Held s t q (b+50) x y v) (st : Stable (working s q) s.mem t.mem)
    (nz : v ≠ 0#64) (fromState : stateBytes s q x) (toBuffer : transport s q y)
    (rd : r.read x 1)
    (wr : r.write y 1) (byte : s.mem.read x = c) :
    ∃ u, Segment r b t (copyStep b x y) u ∧
      Held s u q (b+50) (x+1) (y+1) (v-1) ∧ u.mem = Mem.write t.mem y c := by
  obtain ⟨ip,live,⟨k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11⟩,sp,pt,ar,ck,sent,amount,src,destPtr,val⟩ := h
  have im := loaded e (widen st workOwned)
  have wh := byteStable st (.inr toBuffer) c
  have im2 := loaded e (widen wh workOwned)
  have payload := (st x (workOutside e _ fromState)).trans byte

  have can : canonical (b+50#64) = true := e.c50
  simp [chunk,slot,BitVec.add_assoc] at ck sp
  have trim : Value.trunc .d (c.setWidth 64) = c.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
    have h := c.isLt
    have eq := Nat.and_two_pow_sub_one_eq_mod (c.toNat) 32
    rw [show 2^32 - 1 = 4294967295 by decide, Nat.mod_eq_of_lt (show c.toNat < 2^32 by omega)] at eq
    rw [Nat.mod_eq_of_lt (show c.toNat < 2^64 by omega)]
    exact eq
  let path : List (Fin 44) := [15, 16, 17, 18, 19, 20, 21, 22]
  have all : Located b t path ∧ trace t path = copyStep b x y ∧
      (∀ o ∈ copyStep b x y, permits r o) ∧
      Held s (roll t path) q (b+50) (x+1) (y+1) (v-1) ∧ (roll t path).mem = Mem.write t.mem y c := by
    simp [path,trace,Located,roll,effect,plus,store,load,shiftRight,branch,cmp,zero,
      permits,observationAt,instructions,sites,offsets,Kept,
      Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
      Cpu.undefBit,Value.writeView,ret,e.codeImage,e.entry,e.live,below,
      PeerEvict.X86_64.zeroCompare,HeapFree.X86_64.different,HeapFree.X86_64.zeroTest,
      ShellSize.X86_64.trunc_quad,read,write,slot,chunk,stream,source,dest,word,HeapFree.word,BitVec.add_assoc,
      copyStep,Held,im,im2,payload,nz,ip,live,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10,k11,sp,pt,ar,ck,sent,amount,src,destPtr,val,rd,wr,can,trim,BitVec.sub_eq_add_neg]
  obtain ⟨l,tr,ok,rest⟩ := all
  exact ⟨_,tr ▸ l.run e.code (tr.symm ▸ ok),rest⟩

end Libp2p.ChunkTake.X86_64
