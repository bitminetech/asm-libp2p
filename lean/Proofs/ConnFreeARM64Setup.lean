import Proofs.ConnFreeARM64Memory

namespace Libp2p.ConnFree.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

def Kept (s t : State) : Prop :=
  ∀ i : BitVec 5, 16 ≤ i.toNat → i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

structure Fixed (s t : State) : Prop where
  live : t.status = .Running
  stack : t.sp = frame s
  other : ambient t = ambient {s with sp := frame s}
  regs : Kept s t

structure Args (b : Word) (s t : State) (q : Request) : Prop extends Fixed s t where
  pc : t.pc = b-25392
  memory : t.mem = saved s q
  state : ptr t = ptr s
  request : arg t = frame s+16
  link : t.readReg64 .lr = b+52

def pre : List (Fin 15) := [0,1,2,3,4,5,6,7,8,9,10,11,12]

theorem init (e : CallBoundary b s q) :
    ∃ t, Segment b s (before b s q) t ∧ Args b s t q := by
  have spill := spilled s
  have st := widen spill (Q := edited s q) (fun _ h => .inl h)
  have w := st.word (p := record (ptr s) q+128) (v := 0) (fun _ h => .inr (subrange 128 (by decide) h))
  have z : Stable (edited s q) s.mem (cleared s q) := flag w (fun _ h => .inr (subrange 4 (by decide) h))
  have im := loaded e (widen st (within e.valid))
  have im1 := loaded e (widen w (within e.valid))
  have im2 := loaded e (widen z (within e.valid))
  have im3 := loaded e (widen (savedOk s q) (withinAll e.valid))
  have im4 := loaded e (widen (countedOk s q) (withinAll e.valid))
  have count := liveRead e
  have sub := debitWord e.valid
  have rwc := e.rights _ (countSlot e.valid)
  have g7 := z.2.1 _ _ rwc.1
  have g8 := (z.2.2.1 _ _).trans rwc.2
  have a := spAlignedOf s e.stackAlignment
  have d := spAlignedOf ({s with sp := frame s} : State) (alignment e).1
  have g0 := (e.stack 0 (by decide)).2
  have g1 := (e.stack 8 (by decide)).2
  have g2 := ((countedOk s q).2.2.1 _ _).trans (e.stack 16 (by decide)).2
  have g3 := spill.2.1 _ _ e.request
  have data := e.rights _ (dataSlot e.valid)
  rw [dataAddr] at data
  have g4 := spill.2.1 _ _ data.1
  have g5 := (spill.2.2.1 _ _).trans data.2
  have g6 := (w.2.2.1 _ _).trans e.stateFlag
  have slot := (spill.read64 (a := arg s) (fun i hi h =>
    (e.separate _ (.inl h)).2.2.1 ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.1
  have offset : (spills s).read64 (record (ptr s) q+128) = q.heap.offset := by
    refine (spill.read64 ?_).trans e.fields.2.1
    intro i hi
    apply e.disjoint
    rw [←dataAddr]
    exact stateWord (dataSlot e.valid) ⟨⟨i,hi⟩,rfl⟩
  simp [saved,counted,debit,cleared,clear,zero32,spills,frame,address,State.spAligned,State.readReg64,
    Reg.x29,Reg.lr,Reg.x0,Reg.x1,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,record,
    word,HeapFree.word,RegFile.read] at im im1 im2 im3 im4 g7 g8 sub count a d g0 g1 g2 g3 g4 g5 g6 slot offset
  have loc : Located b s pre := by
    simp [pre,Located,allowed,scalar,address,r64,State.setMem,State.setPC,State.writeReg64,
      State.spAligned,Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,State.readReg64,RegFile.read,RegFile.write,
      e.start,e.running,e.code,a,d,im,im1,im2,im3,im4,g7,g8,count,sub,g0,g1,g2,g3,g4,g5,g6,slot,offset]
  have recd : trace b s pre = before b s q := by
    simp [pre,trace,before,scalar,frame,address,r64,accesses,instructions,PeerRelease.ARM64.accesses,
      State.setPC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,
      Reg.lr,Reg.x29,Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,
      word,HeapFree.word,record,slot,MemWidth.bytes,evalAddrMode,e.start]
    bv_omega
  refine ⟨_,recd ▸ loc.run,?_⟩
  apply Args.mk
  · apply Fixed.mk
    · exact e.running
    · rfl
    · rfl
    intro i hi h29 h30 h31
    have small (k : BitVec 5) (h : k.toNat < 16) : i ≠ k := by intro eq; subst i; omega
    simp [roll,pre,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
      Reg.x29,Reg.lr,Reg.x9,Reg.x10,Reg.x11,Reg.x1,RegFile.read,RegFile.write,h29,h30,h31,small 1#5 (by decide),
      small 9#5 (by decide),small 10#5 (by decide),small 11#5 (by decide)]
  all_goals simp [roll,pre,scalar,address,r64,State.setPC,State.setMem,State.writeReg64,State.readReg64,
    Reg.x29,Reg.lr,Reg.x0,Reg.x1,Reg.x9,Reg.x10,Reg.x11,RegFile.read,RegFile.write,frame,spills,saved,counted,debit,cleared,
    clear,zero32,record,ptr,arg,HeapFree.ARM64.ptr,HeapFree.ARM64.arg,word,HeapFree.word,slot,offset,count,sub]

end Libp2p.ConnFree.ARM64
