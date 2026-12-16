import Proofs.ChunkTakeARM64Call

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

theorem finish (e : CallBoundary b s q) (h : Done b s t q) :
    ∃ f, Segment b t (afterCall b s) f ∧ Preserved s f ∧ f.readReg64 .x0 = 0 ∧
      f.mem = result s q ∧ Footprint s f q := by
  have delta := finalChanges e
  have st := thenWrite (widen (spilled s) (Q:=owned s q) (fun _ h => .inl h))
    (widen delta (Q := owned s q) (fun _ h => .inr h))
  have im := loaded e st
  have g0 := st.2.1 _ _ (e.stack 0 (by decide)).1
  have g1 := st.2.1 _ _ (e.stack 8 (by decide)).1
  simp [word,HeapFree.word] at g0 g1
  have d := spAlignedOf t (by rw [h.stack]; exact (alignment e).1)
  have copy (k : Nat) (hk : k+8 ≤ 16) :
      (result s q).read64 (address (frame s) k) = (spills s).read64 (address (frame s) k) := by
    apply delta.read64
    intro j hj
    have inside := frameWord s k (by omega) (a:=PeerEvict.ARM64.address (address (frame s) k) j)
      ⟨⟨j,hj⟩,rfl⟩
    exact fun h => h.elim (fun st => e.disjoint _ st inside) (fun h => h.elim (e.unaliased _ (.inl inside)) (fun t => (e.apart _ t).2.1 inside))
  have lr : (result s q).read64 (frame s+8) = s.readReg64 .lr :=
    (copy 8 (by decide)).trans (readWordWrite _ _ _)
  have fp : (result s q).read64 (frame s) = s.readReg64 .x29 := by
    have z := (Stable.refl (Contains (frame s+8) 8) (s.mem.write64 (frame s) (s.readReg64 .x29))).word
      (p := frame s+8) (v := s.readReg64 .lr) (fun _ y => y)
    have zero := copy 0 (by decide)
    simp [address] at zero
    refine zero.trans ((z.read64 ?_).trans (readWordWrite _ _ _))
    rintro j hj ⟨k,eq⟩
    unfold PeerEvict.ARM64.address at eq
    bv_omega
  let path : List (Fin 43) := [41,42]
  have sp : frame s + 32#64 = s.sp := BitVec.sub_add_cancel _ _
  simp [State.spAligned,h.stack,State.readReg64,RegFile.read] at d lr fp g0 g1
  have loc : Located b t path := by
    simp [path,Located,scalar,address,r64,allowed,State.setPC,State.writeReg64,State.readReg64,
      h.live,h.pc,h.stack,h.memory,im,State.spAligned,g0,g1,d]
  have record : trace b t path = afterCall b s := by
    simp [path,trace,afterCall,scalar,accesses,instructions,PeerRelease.ARM64.accesses,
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
  · exact h.resultZero
  · unfold Footprint
    change (∀ a, t.mem.perm a = _) ∧ ∀ a, _ → t.mem.cells a = _
    rw [h.memory]
    exact ⟨st.1, st.2.2.2⟩

end Libp2p.ChunkTake.ARM64
