import Proofs.ConnProposeMuxerARM64Memory
namespace Libp2p.ConnProposeMuxer.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem prefix01 (e : CallBoundary b s q) (hf : fits q) (hy : ¬yamux q) (hm : mplex q) :
    ∃ u, Segment b s (start b s q) u ∧ Cursor b s u q 0 ∧ u.mem = booked s q := by
  let path : List (Fin 29) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
  obtain ⟨us,fl,mux,_⟩ := e.fields
  have cap := capacity e.valid
  have gu := e.used
  have gf := e.flags
  have gm := e.muxers
  have gw := e.flagsW
  have gw2 := e.usedW
  have st := flagged (initial s q)
  have im := loaded e st
  have im2 := loaded e (bookedStable s q)
  have yv : q.muxers &&& 1#64 = 0#64 := Classical.byContradiction hy
  have mv : ¬updated q &&& 128#64 = 0#64 := hm
  have grant := (st.2.2.1 _ _).trans gw2
  simp [ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,word,BitVec.ofNat_add,dest,updated,sent,booked,book,hy] at us fl mux gu cap gf gm gw gw2 im im2 yv mv grant
  have all : Located b s path ∧ trace b s path = start b s q ∧
      Cursor b s (roll b s path) q 0 ∧ (roll b s path).mem = booked s q := by
    simp [start,path,Cursor,word,Preserved,Kept,trace,Located,roll,scalar,r64,address,accesses,instructions,
      PeerRelease.ARM64.accesses,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      State.setPState,RegFile.read,RegFile.write,Reg.x29,Reg.lr,ambient,allowed,
      ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,evalAddrMode,MemWidth.bytes,extendVal,
      e.start,e.running,e.code,logic,
      hf,us,fl,mux,gu,cap,gf,gm,gw,gw2,im,im2,yv,mv,grant,hm,hy,source,dest,booked,book,sent,updated,BitVec.ofNat_add] <;> (intro i hi; simp [State.readReg64,RegFile.read,RegFile.write,keepReg i hi 0#5 (by decide),keepReg i hi 1#5 (by decide),keepReg i hi 2#5 (by decide),keepReg i hi 3#5 (by decide),keepReg i hi 4#5 (by decide),keepReg i hi 5#5 (by decide),keepReg i hi 6#5 (by decide),keepReg i hi 7#5 (by decide)])
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ConnProposeMuxer.ARM64
