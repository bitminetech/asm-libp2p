import Proofs.GSSendPartialARM64Lengths
import Models.GSSendPartialARM64Run
import Proofs.GSSendPartialARM64Init
namespace Libp2p.GSSendPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

open GSRpc (Encoding steps zeroShift)
variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

theorem beginHeader (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s) t ∧ Counting (arg s) s t (b+24) (eventPtr s) 0 (spills s) := by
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
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  simp [eventPtr,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6] at im im0 im1 im2 g0 g1 g2 g3 g4 al sp
  let path : List (Fin 61) := [0, 1, 2, 3, 4, 5]
  have all : Located b s path ∧ trace b s path = initial b s ∧
      Counting (arg s) s (roll b s path) (b+24) (eventPtr s) 0 (spills s) := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,GSAlloc.ARM64.carryFlag,
      eventPtr,word,GSRpc.word,GSAlloc.word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,
      e.code,e.start,e.running,ambient,Kept,initial,Counting,im,im0,im1,im2,g0,g1,g2,g3,g4,al,sp]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GSSendPartial.ARM64
