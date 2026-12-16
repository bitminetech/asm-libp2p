import Proofs.ScoreValidARM64Read
namespace Libp2p.ScoreValid.ARM64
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
variable {r : Delivery} {rs : List Delivery}



theorem eventEq {x y : State} (b : Word) (d : ScoreDelivery.Request)
    (a : ptr x = ptr y) (k : input x = input y) :
    ScoreDelivery.ARM64.events b x d = ScoreDelivery.ARM64.events b y d := by
  change ScoreDelivery.ARM64.ptr x = ScoreDelivery.ARM64.ptr y at a
  change ScoreDelivery.ARM64.arg x = ScoreDelivery.ARM64.arg y at k
  simp only [ScoreDelivery.ARM64.events,ScoreDelivery.ARM64.visits,ScoreDelivery.ARM64.firstTrace,ScoreDelivery.ARM64.meshTrace,a,k]

theorem preserved (abi : ScoreDelivery.ARM64.ABI s t) :
    t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.sp = s.sp ∧ contextState t = contextState s ∧
      vectors s t ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  obtain ⟨pc,sp,status,env,gr,vec⟩ := abi
  exact ⟨pc,status,sp,env,vec,gr⟩

theorem dataAfter (e : CallBoundary b s q) (member : r ∈ q.rows)
    (st : Saved s q m) (a : Word) (rs : List Delivery) :
    Saved s q (after s q.cfg a r rs m) ∧
    peek (after s q.cfg a r rs m) (frame s+24) = a+2 ∧
    peek (after s q.cfg a r rs m) (frame s+32) = word rs.length := by
  let n := prepare Memory.write64 (arg s) a r rs m
  have d := adjusted st a r rs
  have sep (i j : Nat) (hi : i+8 ≤ 64) (hj : j+8 ≤ 64) (lt : i+8 ≤ j)
      (p : Memory) (v : Word) :
      peek (poke p (frame s+word j) v) (frame s+word i) = peek p (frame s+word i) :=
    freshWord v (fun _ h => apart hi hj (.inl lt) h)
  have pos : peek n (frame s+24) = a+2 := by
    simp [n,prepare,arg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    refine (sep 24 40 (by decide) (by decide) (by decide) _ _).trans ?_
    refine (sep 24 32 (by decide) (by decide) (by decide) _ _).trans ?_
    exact readWordWrite _ _ _
  have cnt : peek n (frame s+32) = word rs.length := by
    simp [n,prepare,arg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    refine (sep 32 40 (by decide) (by decide) (by decide) _ _).trans ?_
    exact readWordWrite _ _ _
  change Saved s q (ScoreDelivery.reference .arm64 Memory.write64 (ptr s) (charge q.cfg r) n) ∧ _
  have delta : Stable (Contains (ptr s) q.cfg.size) n
      (ScoreDelivery.reference .arm64 Memory.write64 (ptr s) (charge q.cfg r) n) := by
    unfold ScoreDelivery.reference
    split
    · have first : Stable (Contains (ptr s) q.cfg.size) n
          (ScoreDelivery.firstStep .arm64 Memory.write64 (ptr s) (charge q.cfg r) n) := by
        unfold ScoreDelivery.firstStep
        split
        · exact unchanged n _
        exact (unchanged n _).word (e.counters r member 24 (by simp))
      unfold ScoreDelivery.meshStep
      split
      · exact (first).word (e.counters r member 32 (by simp))
      exact first
    exact unchanged n _
  exact ⟨thenWrite d (widen delta (fun _ z => .inr z)),
      (kept delta (fun _ z => e.disjoint _ (stackRange (j:=24) (by decide) z))).trans pos,
      (kept delta (fun _ z => e.disjoint _ (stackRange (j:=32) (by decide) z))).trans cnt⟩

end Libp2p.ScoreValid.ARM64
