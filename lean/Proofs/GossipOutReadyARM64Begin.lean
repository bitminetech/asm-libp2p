import Proofs.GossipOutReadyARM64Flags
namespace Libp2p.GossipOutReady.ARM64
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
variable {r : Entry} {rs : List Entry}
theorem beginHeader (e : CallBoundary b s q) :
    ∃ t, Segment b s (initial b s q) t ∧ AtPC s t (if advertise q = 0 then b+60 else b+52) (marked s q) ∧ ptr t = ptr s := by
  have pair := changed (changed (unchanged s.mem (owned s q)) (frame s) (s.readReg64 .x29)
    (fun _ z => .inl (stackBase z))) (frame s+8) (s.readReg64 .lr)
      (fun _ z => .inl (stackRange (j:=8) (by decide) z))
  have d := packed pair 16 (ptr s) (by decide)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (pair.2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := (d.2.2.1 _ _).trans (e.stack 40 (by decide)).2
  have im0 := loaded e pair
  have im1 := loaded e d
  have im2 := loaded e (stacked s q)
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  have d4 := stacked s q
  have d5 := packed d4 88 q.peer (by decide)
  have d6 := (savedMark e).stable
  have im4 := loaded e d4
  have im5 := loaded e d5
  have im6 := loaded e d6
  have flags := peerUnchanged e
  have peer := (readRequest e d4 16 (by decide)).trans e.header.2.2.1
  have bits := (readRequest e d5 24 (by decide)).trans e.header.2.2.2.1
  have ad := (readRequest e d6 32 (by decide)).trans e.header.2.2.2.2
  have g4 := d4.2.1 _ _ (e.requestRead 16 (by decide))
  have g5 := (d4.2.2.1 _ _).trans (e.stack 88 (by decide)).2
  have g6 := d5.2.1 _ _ e.readable
  have g7 := d5.2.1 _ _ (e.requestRead 24 (by decide))
  have g8 := (d5.2.2.1 _ _).trans e.writable
  have g9 := d6.2.1 _ _ (e.requestRead 32 (by decide))
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.xzr,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,spills,marked,mark] at im0 im1 im2 g0 g1 g2 g3 al sp im4 im5 im6 g4 g5 g6 g7 g8 g9 flags peer bits ad
  let path : List (Fin 50) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  have all : Located b s path ∧ trace b s path = initial b s q ∧
      AtPC s (roll b s path) (if advertise q = 0 then b+60 else b+52) (marked s q) ∧ ptr (roll b s path) = ptr s := by
    by_cases skip : advertise q = 0#64 <;>
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,spills,ambient,Kept,AtPC,      marked,mark,skip,beq_eq_false_iff_ne,initial,e.code,e.start,e.running,im0,im1,im2,g0,g1,g2,g3,al,sp,im4,im5,im6,g4,g5,g6,g7,g8,g9,flags,peer,bits,ad]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide),keepSmall hi 5#5 (by decide),keepSmall hi 6#5 (by decide),keepSmall hi 7#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.GossipOutReady.ARM64
