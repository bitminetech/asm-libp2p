import Proofs.ConnOutARM64Prepare

namespace Libp2p.ConnOut.ARM64
open Arm64
open MsPut.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request}

theorem finish (e : CallBoundary b s q) (h : Done b s t q) :
    ∃ f, Segment b t (restore b s) f ∧ Preserved s f ∧ f.readReg64 .x0 = status q ∧
      f.mem = expected s q ∧ Footprint s f q := by
  have delta := finalChanges e.valid s
  have st := mainStable e.valid delta
  have im := loaded e st (fun _ => ordinary e.valid)
  have g0 := st.2.1 _ _ (stackRW e 0 (by decide)).1
  have g1 := st.2.1 _ _ (stackRW e 8 (by decide)).1
  simp [address] at g0 g1
  have d := spAlignedOf t (by rw [h.stack]; exact frameAlignment e)
  have copy (k : Nat) (hk : k+8 ≤ 16) :
      (expected s q).read64 (address (frame s) k) = (spills s).read64 (address (frame s) k) := by
    have hw := (Stable.refl (Contains (frame s+16) 8) (spills s)).word
      (p := frame s+16) (v := s.readReg64 .x0) (fun _ y => y)
    refine (unchanged e delta k (by omega) (by omega)).trans
      (((stageStable e.valid s).read64 ?_).trans (hw.read64 ?_))
    all_goals
      intro j hj
      rw [show PeerEvict.ARM64.address (address (frame s) k) j = address (frame s) (k+j)
        from addr_add _ _ _]
    · exact addrApart (k := 32) (by decide) (by omega) (by omega)
    · exact addrApart (k := 16) (by decide) (by omega) (by omega)
  have lr : (expected s q).read64 (frame s+8) = s.readReg64 .lr :=
    (copy 8 (by decide)).trans (readWordWrite _ _ _)
  have fp : (expected s q).read64 (frame s) = s.readReg64 .x29 := by
    have z := (Stable.refl (Contains (frame s+8) 8) (s.mem.write64 (frame s) (s.readReg64 .x29))).word
      (p := frame s+8) (v := s.readReg64 .lr) (fun _ y => y)
    have zero := copy 0 (by decide)
    simp [address] at zero
    refine zero.trans ((z.read64 ?_).trans (readWordWrite _ _ _))
    exact fun j hj => addrApart (i := j) (k := 8) (by decide) (by omega) (by omega)
  let path : List (Fin 26) := [24,25]
  have sp : frame s + 176#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [State.spAligned,h.stack,State.readReg64,RegFile.read] at d lr fp g0 g1
  have loc : Located b t path := by
    simp [path,Located,scalar,address,r64,allowed,State.setPC,State.writeReg64,State.readReg64,
      h.live,h.pc,h.stack,h.memory,im,State.spAligned,g0,g1,d]
  have record : trace b t path = restore b s := by
    simp [path,trace,restore,scalar,accesses,instructions,MsPut.ARM64.accesses,
      evalAddrMode,MemWidth.bytes,address,r64,State.setPC,State.writeReg64,State.readReg64,h.pc,h.stack]
  refine ⟨roll b t path,record ▸ loc.run,⟨?_,?_,?_⟩,?_,h.memory,?_⟩
  · simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,
      RegFile.write,h.stack,h.memory,lr]
  · have other := h.other
    simp [ambient,h.stack] at other
    simpa [path,roll,scalar,address,r64,State.setPC,State.writeReg64,ambient,h.stack,sp] using other
  · intro j hj
    by_cases z : j = 31#5
    · subst j; rfl
    have ne : j ≠ 0#5 := by intro bad; subst j; exact (by decide : ¬ 16 ≤ (0#5).toNat) hj
    by_cases a : j = 29#5
    · subst j
      simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,h.stack,h.memory,fp]
    by_cases c : j = 30#5
    · subst j
      simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,
        RegFile.read,RegFile.write,h.stack,h.memory,lr]
    have prev := h.regs j hj a c z
    simp [State.readReg64,RegFile.read,z] at prev
    simp [path,roll,scalar,address,r64,State.setPC,State.writeReg64,State.readReg64,RegFile.read,
      RegFile.write,z,a,c,ne,prev]
  · exact h.result
  · unfold Footprint
    change (∀ a, t.mem.perm a = _) ∧ ∀ a, _ → t.mem.cells a = _
    rw [h.memory]
    exact ⟨st.1, st.2.2.2⟩

end Libp2p.ConnOut.ARM64
