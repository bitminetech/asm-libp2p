import Requirements.GSIDontWant
import Proofs.GSSendIdsWords

namespace Libp2p.GSIDontWant

theorem caps_iff (f : Word) : f &&& 10 = 10 ↔ f.getLsbD 1 = true ∧ f.getLsbD 3 = true := by
  constructor
  · intro h
    have p := congrArg (fun z : Word => z.getLsbD 1) h
    have s := congrArg (fun z : Word => z.getLsbD 3) h
    simp at p s
    exact ⟨p,s⟩
  · rintro ⟨p,s⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [BitVec.getLsbD_and]
    by_cases a : i = 1
    · rw [a,p,Bool.true_and]
    by_cases b : i = 3
    · rw [b,s,Bool.true_and]
    have clear : (10#64).getLsbD i = false := by
      rw [show 10#64 = 2#64 ||| 8#64 by decide,BitVec.getLsbD_or]
      change (Nat.testBit (2^1) i || Nat.testBit (2^3) i) = false
      rw [Nat.testBit_two_pow_of_ne (Ne.symm a), Nat.testBit_two_pow_of_ne (Ne.symm b)]
      rfl
    exact (congrArg (fun b => (f.getLsbD i && b) = b) clear).mpr (by simp)

theorem suppressed (q : Request) (x : Entry) : partialMask q x = 0 ↔
    SendsPartial.result q.enabled x.packet.push.flags x.membership q.topicFlags = 0 := by
  have bit (v : Word) : v &&& 16#64 = 0#64 ↔ v.getLsbD 4 = false := by
    constructor
    · intro h
      have p := congrArg (fun z : Word => z.getLsbD 4) h
      simpa using p
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rw [BitVec.getLsbD_and]
      rw [BitVec.getLsbD_zero]
      by_cases e : i = 4
      · rw [e,h,Bool.false_and]
      have clear : (16#64).getLsbD i = false := Nat.testBit_two_pow_of_ne (Ne.symm e)
      rw [clear,Bool.and_false]
  unfold partialMask mask SendsPartial.result
  by_cases e : q.enabled = 0#64 <;> cases t : q.topicFlags.getLsbD 2 <;>
    cases f : x.packet.push.flags.getLsbD 6 <;> cases m : x.membership.getLsbD 4 <;>
    simp [e,bit] <;> simp_all

theorem eligibility (q : Request) (a : Word) (x : Entry) :
    eligible q a x ↔ intended q a x := by
  have high : tag x = 1 ↔ x.packet.push.tag.extractLsb' 32 32 = 1 := by
    unfold tag
    simp only [← BitVec.toNat_inj,BitVec.extractLsb'_toNat,BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
    change x.packet.push.tag.toNat / 4294967296 = 1 ↔ x.packet.push.tag.toNat / 4294967296 % 4294967296 = 1
    have := x.packet.push.tag.isLt
    omega
  unfold eligible intended GsReady.reference caps sub
  rw [high,caps_iff,suppressed]
  split <;> simp_all <;> grind

/-- The former mesh query used no forbidden flags and a negative-infinity
    floor. Even unordered binary64 scores pass that comparison. -/
theorem meshQuery (x : Entry) (score backoff now : Word) (stride : Nat) :
    let row : Candidates.Row := ⟨x.packet.push.tag.extractLsb' 32 32, x.packet.push.flags,
      x.packet.push.outbound, score, x.membership, backoff⟩
    let query : Candidates.Request := ⟨1,stride,2,0,0xfff0000000000000,now,fun _ => row⟩
    Candidates.accepts query row ↔ GsReady.reference row.state row.flags row.stream = 1 ∧
      x.membership &&& 3 = 3 := by
  have floor : Candidates.sufficient score 0xfff0000000000000 := by
    rintro ⟨bounded,_,lt⟩
    have neg : SortScore.rank 0xfff0000000000000 = -0x7ff0000000000000 := by decide
    rw [neg] at lt
    unfold SortScore.ordered at bounded
    unfold SortScore.rank at lt
    change (if score.toNat < 2^63 then (↑(SortScore.magnitude score) : Int) else -↑(SortScore.magnitude score)) < -0x7ff0000000000000 at lt
    split at lt <;> omega
  dsimp only
  unfold Candidates.accepts
  simp
  exact fun _ _ => floor

theorem outcome {q : Request} (v : Valid q) : Outcome q := by
  suffices h : ∀ a xs, Peers q a xs → ∀ x ∈ xs,
      active q → intended q (word x.packet.push.peer) x →
      x.packet.parts = parts q ∧ GSSendIds.Outcome x.packet from
    fun x hx => ⟨eligibility q _ x,h _ _ v.peers x hx⟩
  intro a xs
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    intro rows y hy on ready
    obtain ⟨atPeer,_,valid,rest⟩ := rows
    rcases List.mem_cons.mp hy with rfl | other
    · rw [atPeer] at ready
      obtain ⟨fields,h⟩ := valid on ((eligibility _ _ _).mpr ready)
      exact ⟨fields,GSSendIds.outcome h⟩
    · exact ih _ rest _ other on ready

end Libp2p.GSIDontWant
