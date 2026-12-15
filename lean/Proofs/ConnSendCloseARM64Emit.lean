import Proofs.ConnSendCloseARM64Check
namespace Libp2p.ConnSendClose.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem emitPath (e : CallBoundary b s q) (hc : ¬quic q) (hf : fits q) :
    Check b s q := by
  obtain ⟨fl,sz,off,cnt,hd⟩ := e.fields
  have im := finishImage e
  obtain ⟨w1,im1,w2,im2,w3,im3,w4,im4,w5,im5⟩ := emission e hf
  have gflags := e.flags
  have gsize := e.size
  have goffset := e.offset
  have gcount := e.count
  have ghandle := e.handle
  have gflagsW := e.flagsW
  simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read] at fl sz off cnt hd im w1 im1 w2 im2 w3 im3 w4 im4 w5 im5 gflags gsize goffset gcount ghandle gflagsW
  have keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) : i ≠ j := by intro eq; subst i; omega
  have roomCheck := roomTest e.valid
  simp [word] at roomCheck
  simp [updated,pending,cleared,hc,hf] at im w1 im1 w2 im2 w3 im3 w4 im4 w5 im5
  all_goals (simp [Check,path,route,events,Preserved,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,
      e.start,e.running,e.code,OnStreamClose.ARM64.compare_z,OnStreamClose.ARM64.carry,
      quicBit,BitVec.getLsbD_or,
      status,reference,result,updated,cleared,pending,appendClose,counted,destination,roomEq e.valid,
      hc,hf,fl,sz,off,cnt,hd,im,w1,im1,w2,im2,w3,im3,w4,im4,w5,im5,gflags,gsize,goffset,gcount,ghandle,gflagsW,roomCheck] <;> (intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide),keepReg i hi 8#5 (by decide),keepReg i hi 9#5 (by decide),keepReg i hi 10#5 (by decide)]))

end Libp2p.ConnSendClose.ARM64
