import Proofs.GSAnnounceARM64Memory
namespace Libp2p.GSAnnounce.ARM64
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
    ∃ t, Segment b s (initial b s) t ∧ AtPC s t (b+24) (spills s) ∧
      input t = input s ∧ t.readReg64 .x2 = q.start ∧ t.readReg64 .x4 = word q.rows.length := by
  have pair := changed (changed (unchanged s.mem (owned s q)) (frame s) (s.readReg64 .x29)
    (fun _ z => .inl (stackBase z))) (frame s+8) (s.readReg64 .lr)
      (fun _ z => .inl (stackRange (j:=8) (by decide) z))
  have d := packed pair 16 (ptr s) (by decide)
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := (pair.2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := (d.2.2.1 _ _).trans (e.stack 40 (by decide)).2
  have g4 := (stacked s q).2.1 _ _ (e.requestRead 8 (by decide))
  have g5 := (stacked s q).2.1 _ _ (e.requestRead 0 (by decide))
  have first := readRequest e (stacked s q) 0 (by decide)
  simp [word,peek] at first
  have start := first.trans e.header.1
  have im0 := loaded e pair
  have im1 := loaded e d
  have im2 := loaded e (stacked s q)
  have count := (readRequest e (stacked s q) 8 (by decide)).trans e.header.2.1
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  simp [word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,spills] at g0 g1 g2 g3 g4 g5 start im0 im1 im2 count al sp
  let path : List (Fin 36) := [0,1,2,3,4,5]
  have all : Located b s path ∧ trace b s path = initial b s ∧
      AtPC s (roll b s path) (b+24) (spills s) ∧ input (roll b s path) = input s ∧
      (roll b s path).readReg64 .x2 = q.start ∧
      (roll b s path).readReg64 .x4 = word q.rows.length := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,input,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,spills,e.code,e.start,e.running,ambient,Kept,initial,AtPC,
      im0,im1,im2,g0,g1,g2,g3,g4,g5,start,count,al,sp]
    all_goals
      intro i hi h29 h30 h31
      simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 0#5 (by decide),keepSmall hi 1#5 (by decide),keepSmall hi 2#5 (by decide),keepSmall hi 3#5 (by decide),keepSmall hi 4#5 (by decide)]
  exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩



end Libp2p.GSAnnounce.ARM64
