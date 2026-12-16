import Proofs.SeenExpireARM64Memory
namespace Libp2p.SeenExpire.ARM64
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

theorem beginHeader (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s) t ∧ AtPC s t (b+24) (spills s) := by
  have im := loaded e (widen (spilled s) (fun _ z => .inl z))

  have pair := changed (changed (unchanged s.mem (localBytes s)) (frame s) (s.readReg64 .x29)
    (fun _ z => stackBase z)) (frame s+8) (s.readReg64 .lr) (fun _ z => stackRange (j:=8) (by decide) z)
  have st := changed pair (frame s+16) (ptr s) (fun _ z => stackRange (j:=16) (by decide) z)
  have im0 := loaded e (widen pair (fun _ z => .inl z))
  have im1 := loaded e (widen st (fun _ z => .inl z))
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (pair.2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := (st.2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have st2 := changed st (frame s+24) (arg s) (fun _ z => stackRange (j:=24) (by decide) z)
  have im2 := loaded e (widen st2 (fun _ z => .inl z))
  have g4 := (st2.2.2.1 _ _).trans (e.stack 32 (by decide)).2
  have st3 := changed st2 (frame s+32) (input s) (fun _ z => stackRange (j:=32) (by decide) z)
  have im3 := loaded e (widen st3 (fun _ z => .inl z))
  have g5 := (st3.2.2.1 _ _).trans (e.stack 40 (by decide)).2
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,count,SeenDropTail.ARM64.ptr,SeenDropTail.ARM64.arg,SeenDropTail.ARM64.input,SeenDropTail.ARM64.count,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7] at im im0 im1 im2 im3 g5 g0 g1 g2 g3 g4 al sp
  let path : List (Fin 32) := [0, 1, 2, 3, 4, 5]
  have all : Located b s path ∧ trace b s path = initial b s ∧
      AtPC s (roll b s path) (b+24) (spills s) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,count,SeenDropTail.ARM64.ptr,SeenDropTail.ARM64.arg,SeenDropTail.ARM64.input,SeenDropTail.ARM64.count,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,
      e.code,e.start,e.running,ambient,Kept,initial,AtPC,im,im0,im1,im2,im3,g5,g0,g1,g2,g3,g4,al,sp]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩


end Libp2p.SeenExpire.ARM64
