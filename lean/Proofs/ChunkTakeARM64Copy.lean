import Proofs.OnStreamCloseARM64Ready
import Proofs.ChunkTakeARM64Start

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem one (e : CallBoundary b s q) {x y v : Word} {c : Byte}
    (h : Held s t q (b+64) x y v) (st : Stable (working s q) s.mem t.mem)
    (nz : v ≠ 0#64) (fromState : stateBytes s q x) (toBuffer : transport s q y)
    (rd : s.mem.canRead x 1 = true)
    (wr : s.mem.canWrite y 1 = true) (byte : s.mem.read8 x = c) :
    ∃ u, Segment b t (copyStep b x y) u ∧
      Held s u q (b+64) (x+1) (y+1) (v-1) ∧ u.mem = Memory.write8 t.mem y c := by
  obtain ⟨ip,live,sp,env,regs,pt,ar,ck,ln,sent,amount,src,destPtr,val⟩ := h
  have im := loaded e (widen st workOwned)
  have wh := byteStable st (.inr toBuffer) c
  have im2 := loaded e (widen wh workOwned)
  have payload := (st.read8 x (workOutside e _ fromState)).trans byte

  have gw := (st.2.2.1 _ _).trans wr
  have gr := st.2.1 _ _ rd
  simp [ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg] at ip sp env pt ar ck ln sent amount src destPtr val
  let path : List (Fin 43) := [16, 17, 18, 19, 20, 21, 22]
  have all : Located b t path ∧ trace b t path = copyStep b x y ∧
      Held s (roll b t path) q (b+64) (x+1) (y+1) (v-1) ∧ (roll b t path).mem = Memory.write8 t.mem y c := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
      evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,OnStreamClose.ARM64.carry,
      HeapFree.ARM64.equalFlag,HeapFree.ARM64.nilFlag,Kept,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg,
      copyStep,Held,im,im2,payload,nz,ip,live,sp,env,pt,ar,ck,ln,sent,amount,src,destPtr,val,gw,gr]
    refine ⟨?_,?_⟩
    · simpa [ambient,sp,live,e.running,frame,BitVec.sub_eq_add_neg] using env
    all_goals
      intro i hi h29 h30 h31
      have orig := regs i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,h31] at orig
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,orig,keepSmall hi 2#5 (by decide),
        keepSmall hi 3#5 (by decide),
        keepSmall hi 8#5 (by decide),
        keepSmall hi 9#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ChunkTake.ARM64
