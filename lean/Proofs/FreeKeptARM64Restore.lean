import Proofs.FreeKeptARM64Call

namespace Libp2p.FreeKept.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem finish (e : CallBoundary b s q) (h : ReadyAt b s t q []) :
    ∃ f, Segment b t (exitPath b s) f ∧ Preserved s f ∧ f.readReg64 .x0 = 0 ∧
      f.mem = t.mem ∧ Footprint s f q := by
  have st := stable h.memory
  have im := loaded e st
  have g0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have g1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  have g2 := st.2.1 _ _ (e.rights _ (keptSlot e.valid)).1
  have first : t.mem.read64 (ptr t+1984) = 0#64 := by rw [h.state]; exact h.atHead.2.1
  have pt := h.state
  simp [word,HeapFree.word,kept,ptr,HeapFree.ARM64.ptr,State.readReg64,RegFile.read] at g0 g1 g2 pt first
  rw [←pt] at g2
  have d := spAlignedOf t (by rw [h.stack]; exact (alignment e).1)
  have lr : t.mem.read64 (frame s+8) = s.readReg64 .lr :=
    (untouched h.memory e 8 (by decide)).trans ((earlier (pair s) (frame s) (ptr s) 8 16
      (by decide) (by decide)).trans (readWordWrite _ _ _))
  have fp : t.mem.read64 (frame s) = s.readReg64 .x29 := by
    have a := (untouched h.memory e 0 (by decide)).trans ((earlier (pair s) (frame s) (ptr s) 0 16
      (by decide) (by decide)).trans (earlier (s.mem.write64 (frame s) (s.readReg64 .x29)) (frame s)
        (s.readReg64 .lr) 0 8 (by decide) (by decide)))
    simp [address] at a
    exact a.trans (readWordWrite _ _ _)
  let path : List (Fin 16) := [3,4,13,14,15]
  have sp : frame s + 32#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [State.spAligned,h.stack,State.readReg64,RegFile.read] at d lr fp g0 g1
  have loc : Located b t path := by
    simp [path,Located,scalar,address,r64,allowed,State.setPC,State.writeReg64,State.readReg64,
      h.live,h.pc,h.stack,RegFile.read,RegFile.write,g2,first,im,State.spAligned,g0,g1,d]
  have record : trace b t path = exitPath b s := by
    simp [path,trace,exitPath,scalar,accesses,instructions,PeerRelease.ARM64.accesses,
      evalAddrMode,MemWidth.bytes,address,r64,State.setPC,State.writeReg64,State.readReg64,h.pc,h.stack,RegFile.read,RegFile.write,ptr,HeapFree.ARM64.ptr,first,pt]
    all_goals try simp [←pt,first]
  refine ⟨roll b t path,record ▸ loc.run,⟨?_,?_,?_⟩,?_,rfl,?_⟩
  · simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,
      RegFile.write,h.stack,lr]
  · have other := h.other
    simp [ambient,h.stack] at other
    simpa [path,roll,scalar,address,r64,State.setPC,State.writeReg64,ambient,h.stack,sp] using other
  · intro j hj
    by_cases z : j = 31#5
    · subst j; rfl
    have ne : j ≠ 0#5 := by intro bad; subst j; exact (by decide : ¬ 16 ≤ (0#5).toNat) hj
    have nine : j ≠ 9#5 := by intro bad; subst j; contradiction
    by_cases a : j = 29#5
    · subst j
      simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,h.stack,fp]
    by_cases c : j = 30#5
    · subst j
      simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,h.stack,lr]
    have prev := h.regs j hj a c z
    simp [State.readReg64,RegFile.read,z] at prev
    simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,
      RegFile.write,z,a,c,ne,nine,prev]
  · rfl
  · unfold Footprint
    change (∀ a, t.mem.perm a = _) ∧ ∀ a, _ → t.mem.cells a = _
    exact ⟨st.1, st.2.2.2⟩

end Libp2p.FreeKept.ARM64
