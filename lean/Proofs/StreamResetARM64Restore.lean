import Proofs.StreamResetTrailer
import Proofs.StreamResetARM64Call

namespace Libp2p.StreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem finish (e : CallBoundary b s q) (h : ReadyAt b s t q []) :
    ∃ f, Segment b t (exitPath b s q) f ∧ Preserved s f ∧ f.readReg64 .x0 = 0 ∧
      f.mem = finishState Memory.write64 (ptr s) q t.mem ∧ Footprint s f q := by
  have st := stable h.memory
  have im := loaded e st
  have first : t.mem.read64 (record (ptr s) q+88) = 18446744073709551615#64 := h.atHead.2.1
  have stream := h.stream
  let fin := finishState Memory.write64 (ptr s) q t.mem
  have d1 := h.memory.word (p:=record (ptr s) q+96) (v:=-1) (fun _ x => .inl (stateField s e.valid 96 rfl (by decide) x))
  have d2 := d1.word (p:=record (ptr s) q+104) (v:=0) (fun _ x => .inl (stateField s e.valid 104 rfl (by decide) x))
  have d3 : Stable (dirty s q) (spills s q) fin := d2.word (fun _ x => .inl (stateField s e.valid 24 rfl (by decide) x))
  have endSt := stable d3
  have im1 := loaded e (stable d1)
  have im2 := loaded e (stable d2)
  have im3 := loaded e endSt
  have g0 := endSt.2.1 _ _ (e.stack 0 (by decide)).1
  have g1 := endSt.2.1 _ _ (e.stack 8 (by decide)).1
  have g2 := st.2.1 _ _ (fieldRights e 88 rfl (by decide)).1
  have g3 := (st.2.2.1 _ _).trans (fieldRights e 96 rfl (by decide)).2
  have g4 := ((stable d1).2.2.1 _ _).trans (fieldRights e 104 rfl (by decide)).2
  have g5 := (stable d2).2.1 _ _ (fieldRights e 24 rfl (by decide)).1
  have g6 := ((stable d2).2.2.1 _ _).trans (fieldRights e 24 rfl (by decide)).2
  have flag := flagRead (laws e) e.valid h.atHead
  have z : (AddWithCarry64 (18446744073709551615#64) (1#64) false).2.z = true := by decide +kernel
  have d := spAlignedOf t (by rw [h.stack]; exact (alignment e).1)
  have lr : fin.read64 (frame s+8) = s.readReg64 .lr :=
    ((untouched d3 e 8 (by decide)).trans (earlier (initialFrame s) (frame s) (record (ptr s) q) 8 32 (by decide) (by decide))).trans ((earlier (pair s) (frame s) (ptr s) 8 16
      (by decide) (by decide)).trans (readWordWrite _ _ _))
  have fp : fin.read64 (frame s) = s.readReg64 .x29 := by
    have a := ((untouched d3 e 0 (by decide)).trans (earlier (initialFrame s) (frame s) (record (ptr s) q) 0 32 (by decide) (by decide))).trans ((earlier (pair s) (frame s) (ptr s) 0 16
      (by decide) (by decide)).trans (earlier (s.mem.write64 (frame s) (s.readReg64 .x29)) (frame s)
        (s.readReg64 .lr) 0 8 (by decide) (by decide)))
    simp [address] at a
    exact a.trans (readWordWrite _ _ _)
  let path : List (Fin 29) := [6,7,8,18,19,20,21,22,23,24,25,26,27,28]
  have sp : frame s + 48#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [State.spAligned,h.stack,State.readReg64,RegFile.read,fin,finishState,resetFlags,word,HeapFree.word]
    at d lr fp g0 g1 g2 g3 g4 g5 g6 im1 im2 im3 flag first stream
  have loc : Located b t path := by
    simp [path,Located,scalar,State.setMem,State.setPState,stream,first,z,flag,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,address,r64,allowed,State.setPC,State.writeReg64,State.readReg64,
      h.live,h.pc,h.stack,RegFile.read,RegFile.write,g2,g3,g4,g5,g6,im1,im2,im3,first,im,State.spAligned,g0,g1,d]
  have recd : trace b t path = exitPath b s q := by
    simp [path,trace,exitPath,scalar,State.setMem,State.setPState,stream,first,z,flag,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,accesses,instructions,PeerRelease.ARM64.accesses,
      evalAddrMode,MemWidth.bytes,address,r64,State.setPC,State.writeReg64,State.readReg64,h.pc,h.stack,RegFile.read,RegFile.write,first]

  refine ⟨roll b t path,recd ▸ loc.run,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · simp [path,roll,scalar,State.setMem,State.setPState,stream,first,z,flag,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64,
      RegFile.write,h.stack,lr]
  · have other := h.other
    simp [ambient,h.stack] at other
    simpa [path,roll,scalar,State.setMem,State.setPState,stream,first,z,flag,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,address,r64,State.setPC,State.writeReg64,ambient,h.stack,sp] using other
  · intro j hj
    by_cases last : j = 31#5
    · subst j; rfl
    have ne : j ≠ 0#5 := by intro bad; subst j; exact (by decide : ¬ 16 ≤ (0#5).toNat) hj
    have nine : j ≠ 9#5 := by intro bad; subst j; contradiction
    have ten : j ≠ 10#5 := by intro bad; subst j; contradiction
    by_cases a : j = 29#5
    · subst j
      simp [path,roll,scalar,State.setMem,State.setPState,stream,first,z,flag,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,h.stack,fp]
    by_cases c : j = 30#5
    · subst j
      simp [path,roll,scalar,State.setMem,State.setPState,stream,first,z,flag,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,h.stack,lr]
    have prev := h.regs j hj a c last
    simp [State.readReg64,RegFile.read,last] at prev
    simp [path,roll,scalar,State.setMem,State.setPState,stream,first,z,flag,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64,
      RegFile.write,last,a,c,ne,nine,ten,prev]
  · simp [path,roll,scalar,State.setMem,State.setPState,stream,first,z,flag,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64]
  · have f : (roll b t path).mem = fin := by simp [path,roll,scalar,State.setMem,State.setPState,stream,first,z,flag,fin,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64]
    exact f
  · have f : (roll b t path).mem = fin := by simp [path,roll,scalar,State.setMem,State.setPState,stream,first,z,flag,fin,finishState,resetFlags,r64,address,State.readReg64,RegFile.read,RegFile.write,State.setPC,State.writeReg64]
    unfold Footprint
    rw [f]
    change (∀ a, fin.perm a = _) ∧ ∀ a, _ → fin.cells a = _
    exact ⟨endSt.1, endSt.2.2.2⟩

end Libp2p.StreamReset.ARM64
