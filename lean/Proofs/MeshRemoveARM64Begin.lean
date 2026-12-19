import Proofs.MeshRemoveARM64Memory
namespace Libp2p.MeshRemove.ARM64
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


structure Entered (b : Word) (s t : State) : Prop where
  ip : t.pc = b+12080
  running : t.status = .Running
  stk : t.sp = frame s
  mem : t.mem = spills s
  saved : ScoreMeshLeave.ARM64.retained t = ScoreMeshLeave.ARM64.retained {s with sp := frame s}
  link : t.readReg64 .lr = b+16
  cell : ptr t = ptr s
  topic : arg t = arg s
  now : t.readReg64 .x2 = s.readReg64 .x2
  scoring : t.readReg64 .x3 = s.readReg64 .x3
  flags : t.fpsr = s.fpsr
  regs : ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)
  vec : ∀ i, t.readVReg128 i = s.readVReg128 i

theorem beginHeader (e : CallBoundary b s q) :
    ∃ t, Segment b s (before b s) t ∧ Entered b s t := by
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e)
  have w0 := (e.stack 0 (by decide)).2
  have w1 := (e.stack 8 (by decide)).2
  have h := widen (saved s) (Q:=owned s) (fun _ => Or.inl)
  have w2 := (h.2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have w3 := (h.2.2.1 _ _).trans (e.stack 24 (by decide)).2
  have i1 := loaded e h
  have i2 := loaded e (widen (spilled s) (fun _ => Or.inl))
  simp [word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,pair] at al sp w0 w1 w2 w3 i1 i2
  let path : List (Fin 13) := [0,1,2,3]
  have run : Located b s path ∧ trace b s path = before b s := by
    simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,before,e.start,e.running,e.code,al,sp,w0,w1,w2,w3,i1,i2]
  refine ⟨_,run.2 ▸ run.1.run,?_⟩
  constructor
  all_goals simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,allowed,
      evalAddrMode,MemWidth.bytes,address,logic,
      word,frame,spills,BitVec.sub_eq_add_neg,BitVec.add_assoc,peek,poke,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,e.running,ScoreMeshLeave.ARM64.retained,ambient,State.readVReg128]
  all_goals try intro i hi h1 h2; simp [h1,h2]

end Libp2p.MeshRemove.ARM64
