import Proofs.McShiftARM64Timed
namespace Libp2p.McShift.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)
variable {r : Row} {rs : List Row}


def Packed (s t : State) := ptr t = ptr s ∧ McDropTail.ARM64.arg t = arg s

theorem called (e : CallBoundary b s q) (h : AtPC s t (b+88) m)
    (st : Saved s q m) (args : Ready s t q.cfg r)
    (data : m.read64 (ptr s+offset q.cfg r+48) = r.heap.offset)
    (rd : s.mem.canRead (ptr s+offset q.cfg r+48) 8 = true) :
    ∃ u, Segment b t (invoke b s q.cfg r) u ∧
      AtPC s u (b-45280) (prepare Memory.write64 (arg s) q.cfg r m) ∧
      Packed s u ∧ u.readReg64 .lr = b+124 := by
  obtain ⟨ip,live,stk,env,regs,fp,mem⟩ := h
  have total := full st
  have im := loaded e total
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have live0 := e.running
  obtain ⟨idx,old,cap,stride,off,row⟩ := args
  have read := total.2.1 _ _ rd
  have dbl := twice q.cfg.capacity
  have st0 := st
  have g0 := ((full st0).2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have st1 := packed st0 0 r.heap.offset (by decide)
  have im1 := loaded e (full st1)
  have g1 := ((full st1).2.2.1 _ _).trans (e.stack 32 (by decide)).2
  have st2 := packed st1 8 (word (2*q.cfg.capacity)) (by decide)
  have im2 := loaded e (full st2)
  have g2 := ((full st2).2.2.1 _ _).trans (e.stack 40 (by decide)).2
  have st3 := packed st2 16 (word r.del.target.index) (by decide)
  have im3 := loaded e (full st3)
  have g3 := ((full st3).2.2.1 _ _).trans (e.stack 48 (by decide)).2
  have st4 := packed st3 24 (word q.cfg.stride) (by decide)
  have im4 := loaded e (full st4)
  have g4 := ((full st4).2.2.1 _ _).trans (e.stack 56 (by decide)).2
  have st5 := packed st4 32 (offset q.cfg r) (by decide)
  have im5 := loaded e (full st5)
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at ip live stk env fp mem im sp idx old cap stride off row read dbl data g0 g1 g2 g3 g4 im1 im2 im3 im4 im5
  have same := env
  simp [ambient,stk,live,live0] at same
  let path : List (Fin 35) := [22,23,24,25,26,27,28,29,30]
  have all : Located b t path ∧ trace b t path = invoke b s q.cfg r ∧
      AtPC s (roll b t path) (b-45280) (prepare Memory.write64 (arg s) q.cfg r m) ∧
      Packed s (roll b t path) ∧ (roll b t path).readReg64 .lr = b+124 := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,count,McDropTail.ARM64.ptr,McDropTail.ARM64.arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      ip,live,stk,fp,mem,Kept,ambient,same,im,sp,live0,AtPC,Params,
      invoke,idx,old,cap,stride,off,row,read,dbl,data,g0,g1,g2,g3,g4,im1,im2,im3,im4,im5,prepare,Packed]
    all_goals try
      intro i hi x y z
      have prev := regs i hi x y z
      simp [State.readReg64,RegFile.read,z] at prev
      simp [x,y,z,prev,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.McShift.ARM64
