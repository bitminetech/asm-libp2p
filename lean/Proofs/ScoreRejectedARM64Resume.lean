import Proofs.ScoreRejectedARM64Read
namespace Libp2p.ScoreRejected.ARM64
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



theorem eventEq {x y : State} (b : Word) (d : ScoreInvalid.Request)
    (a : ptr x = ptr y) (k : input x = input y) :
    ScoreInvalid.ARM64.events b x d = ScoreInvalid.ARM64.events b y d := by
  change ScoreInvalid.ARM64.ptr x = ScoreInvalid.ARM64.ptr y at a
  change ScoreInvalid.ARM64.arg x = ScoreInvalid.ARM64.arg y at k
  simp only [ScoreInvalid.ARM64.events,ScoreInvalid.ARM64.visits,ScoreInvalid.ARM64.extra,a,k]

theorem preserved {d : ScoreInvalid.Request} (e : ScoreInvalid.ARM64.CallBoundary b s d)
    (run : ScoreInvalid.ARM64.Execution b s t d) (abi : ScoreInvalid.ARM64.ABI b s t d) :
    t.pc = s.readReg64 .lr ∧ t.status = s.status ∧ t.sp = s.sp ∧ contextState t = contextState s ∧
      vectors s t ∧ ∀ i : BitVec 5, 16 ≤ i.toNat → t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  unfold ScoreInvalid.ARM64.ABI at abi
  split at abi
  · rename_i h
    obtain ⟨hsc,hu,hf⟩ := (ScoreInvalid.outcome d).mp h
    obtain ⟨v,head,ready⟩ := ScoreInvalid.ARM64.found e hsc hu hf
    obtain ⟨w,other,tail⟩ := run
    cases ScoreInvalid.ARM64.segment_unique head other rfl
    rw [if_pos h] at tail
    obtain ⟨y,actual,_,_,_,_,_,retained,_,gr,vr⟩ :=
      BehaviourPenalty.ARM64.executes _ _ (e.update h v ready)
    have same := ScoreInvalid.ARM64.bodyUnique actual tail.1
    subst y
    obtain ⟨_,_,_,_,_,_,_,ctx,regs⟩ := ready
    refine ⟨abi.1,abi.2.2.1,abi.2.1,?_,?_,?_⟩
    · exact (congrArg ambient retained).trans
        (congrArg (fun z : State => { z with fpsr := 0, vregs := VRegFile.empty }) ctx)
    · intro i z o
      have sameVec := congrArg (fun z : State => z.readVReg128 i) ctx
      exact (vr i z o).trans sameVec
    · intro i hi
      exact (gr i (keepSmall hi 0 (by decide)) (keepSmall hi 1 (by decide))).trans (regs i hi)
  · obtain ⟨pc,ctx,regs⟩ := abi
    have sp := congrArg State.sp ctx
    have live := congrArg State.status ctx
    have sameVec (i : BitVec 5) := congrArg (fun z : State => z.readVReg128 i) ctx
    exact ⟨pc,live,sp,
      congrArg (fun z : State => { z with fpsr := 0, vregs := VRegFile.empty }) ctx,
      fun i _ _ => sameVec i,regs⟩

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
  change Saved s q (ScoreInvalid.reference .arm64 Memory.write64 (ptr s) (charge q.cfg r) n) ∧ _
  unfold after applyOne ScoreInvalid.reference
  split
  · have delta : Stable (Contains (ptr s) q.cfg.size) n
        (n.write64 (ScoreInvalid.cell (ptr s) (charge q.cfg r))
          (ScoreInvalid.increment .arm64 (charge q.cfg r)).1) :=
      (unchanged n _).word (e.counters r member)
    exact ⟨thenWrite d (widen delta (fun _ z => .inr z)),
      (kept delta (fun _ z => e.disjoint _ (stackRange (j:=24) (by decide) z))).trans pos,
      (kept delta (fun _ z => e.disjoint _ (stackRange (j:=32) (by decide) z))).trans cnt⟩
  · exact ⟨d,pos,cnt⟩

end Libp2p.ScoreRejected.ARM64
