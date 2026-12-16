import Proofs.OnStreamCloseARM64Ready
import Proofs.ChunkTakeARM64Held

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


theorem beginCopy (e : CallBoundary b s q) :
    ∃ u, Segment b s (initial b s q ++ (if remaining q < q.limit then [] else clamp b) ++ prepareCopy b s) u ∧
      Held s u q (b+64) (source (ptr s) q) (dest (dst s) q) (count q) ∧ u.mem = spills s := by
  have gl := (grantCell e (chunkCell e.valid (ptr s) 8 (by decide) (by decide))).1
  have gs := (grantCell e (chunkCell e.valid (ptr s) 16 (by decide) (by decide))).1

  have carry (x y : Word) : (AddWithCarry64 x (~~~y) true).2.c = !decide (x < y) := OnStreamClose.ARM64.carry x y
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have al := spAlignedOf s e.stackAlignment
  have sp := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have im := loaded e (widen (spilled s) (fun _ h => .inl h))
  have g2 := (spilled s).2.1 _ _ e.request
  have g3 := (spilled s).2.1 _ _ gl
  have g4 := (spilled s).2.1 _ _ gs
  have g5 := (spilled s).2.1 _ _ e.limitRead
  have g6 := (spilled s).2.1 _ _ e.shiftRead
  have f := spillFields e

  have h0 := f.heap.1
  have h1 := f.limit
  have h2 := f.shift
  have h3 := f.length
  have h4 := f.sent
  simp [ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
      word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg] at g0 g1 g2 g3 g4 g5 g6 al sp im h0 h1 h2 h3 h4
  by_cases lt : remaining q < q.limit
  · rw [if_pos lt]
    simp [remaining,BitVec.lt_def,BitVec.sub_eq_add_neg] at lt
    let path : List (Fin 43) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15]
    have all : Located b s path ∧ trace b s path = initial b s q ++ [] ++ prepareCopy b s ∧
        Held s (roll b s path) q (b+64) (source (ptr s) q) (dest (dst s) q) (count q) ∧ (roll b s path).mem = spills s := by
      simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
        evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,OnStreamClose.ARM64.carry,
        HeapFree.ARM64.equalFlag,HeapFree.ARM64.nilFlag,Kept,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
        word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg,
        initial,clamp,prepareCopy,Held,count,remaining,BitVec.lt_def,lt,g0,g1,g2,g3,g4,g5,g6,al,sp,im,h0,h1,h2,h3,h4,carry]
      all_goals
        intro i hi h29 h30 h31
        simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),
          keepSmall hi 3#5 (by decide),
          keepSmall hi 4#5 (by decide),
          keepSmall hi 5#5 (by decide),
          keepSmall hi 6#5 (by decide),
          keepSmall hi 7#5 (by decide),
          keepSmall hi 8#5 (by decide)]
    exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩
  · rw [if_neg lt]
    simp [remaining,BitVec.lt_def,BitVec.sub_eq_add_neg] at lt
    have ge := Nat.not_lt_of_ge lt
    let path : List (Fin 43) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
    have all : Located b s path ∧ trace b s path = initial b s q ++ clamp b ++ prepareCopy b s ∧
        Held s (roll b s path) q (b+64) (source (ptr s) q) (dest (dst s) q) (count q) ∧ (roll b s path).mem = spills s := by
      simp [path,trace,Located,roll,scalar,r64,accesses,instructions,PeerRelease.ARM64.accesses,
        State.setPC,State.setMem,State.writeReg64,State.setPState,RegFile.write,ambient,allowed,
        evalAddrMode,MemWidth.bytes,address,e.start,e.running,e.code,logic,OnStreamClose.ARM64.carry,
        HeapFree.ARM64.equalFlag,HeapFree.ARM64.nilFlag,Kept,ptr,arg,dst,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,State.readReg64,RegFile.read,State.spAligned,
        Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x4,Reg.x5,Reg.x6,Reg.x7,Reg.x8,Reg.x9,
        word,HeapFree.word,frame,spills,chunk,stream,source,dest,BitVec.sub_eq_add_neg,
        initial,clamp,prepareCopy,Held,count,remaining,BitVec.lt_def,lt,g0,g1,g2,g3,g4,g5,g6,al,sp,im,h0,h1,h2,h3,h4,carry,ge]
      all_goals
        intro i hi h29 h30 h31
        simp [State.readReg64,RegFile.read,RegFile.write,h29,h30,h31,keepSmall hi 2#5 (by decide),
          keepSmall hi 3#5 (by decide),
          keepSmall hi 4#5 (by decide),
          keepSmall hi 5#5 (by decide),
          keepSmall hi 6#5 (by decide),
          keepSmall hi 7#5 (by decide),
          keepSmall hi 8#5 (by decide)]
    exact ⟨_,all.2.1 ▸ all.1.run,all.2.2⟩

end Libp2p.ChunkTake.ARM64
