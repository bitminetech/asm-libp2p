import Proofs.OnStreamResetARM64Memory
import Proofs.OnStreamResetARM64Bound
namespace Libp2p.OnStreamReset.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem restored (s : State) : (paired s).read64 (frame s) = s.readReg64 .x29 ∧
    (paired s).read64 (frame s+8) = s.readReg64 .lr := by
  have f := StreamReset.ARM64.earlier (s.mem.write64 (frame s) (s.readReg64 .x29)) (frame s)
    (s.readReg64 .lr) 0 8 (by decide) (by decide)
  simp [StreamReset.ARM64.address] at f
  exact ⟨f.trans (readWordWrite _ _ _),readWordWrite _ _ _⟩

theorem saved (e : CallBoundary b s q) (a : Args b s t q)
    (st : Stable (StreamReset.ARM64.owned t q.reset) t.mem u.mem) (i : Nat) (hi : i ≤ 8) :
    u.mem.read64 (frame s+word i) = (paired s).read64 (frame s+word i) := by
  refine (st.read64 ?_).trans ?_
  · intro j hj z
    rcases z with z|z
    · change Contains (t.sp-48) 48 _ at z
      rw [a.sp] at z
      obtain ⟨l,hl⟩ := z
      have := l.isLt
      simp only [PeerEvict.ARM64.address,word,HeapFree.word] at hl
      bv_omega
    change Contains (ptr t) q.reset.heap.extent _ at z
    rw [a.state,←e.valid.extent] at z
    exact e.disjoint _ z (localWord s i (by omega) ⟨⟨j,hj⟩,rfl⟩)
  rw [a.mem]
  exact StreamReset.ARM64.earlier (paired s) (frame s) _ i 16 (by omega) (by decide)

theorem verified (e : CallBoundary b s q) :
    ∃ t, Run b s t q ∧ Preserved s t ∧ ptr t = 0 ∧ t.mem = result b s q ∧
      Footprint s t q ∧ (found q → ChildSafe (b+464) (seed b s q) q.reset.nodes) := by
  obtain ⟨t,first,⟨live,sp,other,fp,choice⟩,kept⟩ := setup e
  by_cases h : found q
  · rw [if_pos h] at choice
    obtain ⟨pc,p,ar,lr,m⟩ := choice
    have a : Args b s t q := ⟨pc,p,ar,lr,m,sp,live,fp⟩
    have bd := boundary e h a
    obtain ⟨v,run,abi,_,mem,foot,safe⟩ := StreamReset.ARM64.verified bd
    have st := childStable mem foot
    have full : Stable (owned s q) s.mem v.mem := by
      refine StreamReset.ARM64.thenWrite ?_ (StreamReset.ARM64.widen st (fun _ z => (within e a z).1))
      rw [m]
      exact StreamReset.ARM64.widen (stageStable s q) (fun _ z => .inl z)
    have kept' : StreamReset.ARM64.Kept s v :=
      fun j hj n l r => (abi.2.2 j hj).trans (kept j hj n l r)
    have up : v.sp = t.sp := by have w := congrArg State.sp abi.2.1; exact w
    have status : v.status = t.status := by have w := congrArg State.status abi.2.1; exact w
    have fp' := saved e a st 0 (by decide)
    simp [word,HeapFree.word] at fp'
    obtain ⟨f,last,pres,zero,fm,outer⟩ := finish e (status.trans live) kept' (abi.1.trans lr) (up.trans sp)
      (abi.2.1.trans other) full (fp'.trans (restored s).1) ((saved e a st 8 (by decide)).trans (restored s).2)
    have same : StreamReset.ARM64.ptr t = ptr s := p
    refine ⟨f,⟨t,first,?_⟩,pres,zero,fm.trans (mem.trans ?_),outer,fun _ => ?_⟩
    · rw [if_pos h]
      exact ⟨v,bd,run,traceEq same ar sp,last⟩
    · have mar : StreamReset.ARM64.marshal t = StreamReset.ARM64.marshal (seed b s q) := by
        funext m v
        simp only [StreamReset.ARM64.marshal,StreamReset.ARM64.frame,sp,seed]
      rw [StreamReset.ARM64.result,mar]
      simp only [result,reference,if_neg ((selected_iff e.valid).mpr h),StreamReset.ARM64.result,
        StreamReset.ARM64.spills,StreamReset.ARM64.initialFrame,StreamReset.ARM64.marshal,
        StreamReset.ARM64.frame,m,sp,same,fp,lr]
      rfl
    · change StreamReset.ARM64.Safe _ _ _
      simpa only [StreamReset.ARM64.Safe,StreamReset.ARM64.middle,StreamReset.ARM64.frame,same,sp] using safe
  rw [if_neg h] at choice
  obtain ⟨pc,m⟩ := choice
  obtain ⟨f,last,pres,zero,fm,outer⟩ := finish e live kept pc sp other
    (by rw [m];exact StreamReset.ARM64.widen (pairStable s) (fun _ z => .inl z))
    (by rw [m];exact (restored s).1) (by rw [m];exact (restored s).2)
  have z : selected q = 0 := Classical.byContradiction (fun n => h ((selected_iff e.valid).mp n))
  exact ⟨f,⟨t,first,by rw [if_neg h];exact last⟩,pres,zero,by rw [fm,m,result,if_pos z],outer,fun g => (h g).elim⟩

end Libp2p.OnStreamReset.ARM64
