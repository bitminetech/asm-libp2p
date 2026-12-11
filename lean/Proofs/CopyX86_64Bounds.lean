import Proofs.CopyX86_64Schedule
import Requirements.CopyX86_64Equal

namespace Libp2p.Copy.X86_64

open X86

theorem quietWithin (read write : Val → Prop) : AccessWithin read write quiet := by
  constructor <;> intro _ _ h <;> cases h

theorem passAccessBounds {width : Nat} {src dst : Val} {a : Access}
    (seen : a ∈ passAccess width src dst) :
    AccessWithin (Region src width) (Region dst width) a := by
  simp only [passAccess, List.mem_cons, List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact quietWithin _ _
  · constructor
    · intro p n eq
      cases Option.some.inj eq
      exact fun i hi => ⟨i, hi, rfl⟩
    · intro _ _ h
      cases h
  · constructor
    · intro _ _ h
      cases h
    · intro p n eq
      cases Option.some.inj eq
      exact fun i hi => ⟨i, hi, rfl⟩

theorem AccessWithin.mono {r w r' w' : Val → Prop} {a : Access}
    (h : AccessWithin r w a) (read : ∀ x, r x → r' x) (write : ∀ x, w x → w' x) :
    AccessWithin r' w' a :=
  ⟨fun p n eq i hi => read _ (h.1 p n eq i hi), fun p n eq i hi => write _ (h.2 p n eq i hi)⟩

theorem regionMono {base : Val} {n m : Nat} (enough : n ≤ m) {a : Val} :
    Region base n a → Region base m a := fun ⟨i, hi, eq⟩ => ⟨i, Nat.lt_of_lt_of_le hi enough, eq⟩

theorem regionShift {base : Val} {offset n m : Nat} (enough : offset + n ≤ m) {a : Val} :
    Region (base + BitVec.ofNat 64 offset) n a → Region base m a := by
  rintro ⟨i, hi, eq⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  exact ⟨offset + i, by omega, eq⟩

theorem passesAccessBounds (width count : Nat) (src dst : Val) (a : Access)
    (seen : a ∈ passesAccess width count src dst) :
    AccessWithin (Region src (width * count)) (Region dst (width * count)) a := by
  induction count generalizing src dst with
  | zero => cases seen
  | succ count ih =>
    simp only [passesAccess, List.mem_append] at seen
    rw [Nat.mul_succ]
    rcases seen with here | later
    · exact (passAccessBounds here).mono (fun _ => regionMono (by omega)) (fun _ => regionMono (by omega))
    · exact (ih _ _ later).mono (fun _ => regionShift (by omega)) (fun _ => regionShift (by omega))

theorem payloadAccessBounds (src dst count : Val) (a : Access)
    (seen : a ∈ payloadAccess src dst count) :
    AccessWithin (Region src count.toNat) (Region dst count.toNat) a := by
  simp only [payloadAccess, List.mem_append] at seen
  rcases seen with ((wide | quietSteps) | narrow) | quietSteps
  · exact (passesAccessBounds _ _ _ _ _ wide).mono (fun _ => regionMono (by omega))
      (fun _ => regionMono (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at quietSteps
    rcases quietSteps with rfl | rfl <;> exact quietWithin _ _
  · exact (passesAccessBounds _ _ _ _ _ narrow).mono (fun _ => regionShift (by omega))
      (fun _ => regionShift (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at quietSteps
    rcases quietSteps with rfl | rfl <;> exact quietWithin _ _

theorem payloadRegions {base : Val} {s : Cpu} {ext aux : Nat} (e : Entry base s ext aux)
    {src dst count : Val} (planned : (callPlan s).2 = some (src, dst, count)) :
    (∀ p, Region src count.toNat p → Readable s ext aux p) ∧
    (∀ p, Region dst count.toNat p → Region s.regs.rdx aux p) := by
  obtain ⟨r, resolved, srcEq, dstEq, countEq⟩ := plan_ranges e.layout planned
  obtain ⟨_, keptDst, keptSrc⟩ := resolved_bounds _ _ _ _ e.layout resolved
  obtain ⟨srcFit, dstFit⟩ := resolved_fit e.layout resolved
  rw [srcEq, countEq] at srcFit keptSrc
  rw [dstEq, countEq] at dstFit keptDst
  have extEq : (readJob s).toJob.sourceExtent = ext := e.sourceMatch
  have auxEq : (readJob s).toJob.stateExtent = aux := e.stateMatch
  have fromWithin {b a : Val} {n : Nat} (h : Within b.toNat n a.toNat) : Region b n a := by
    refine ⟨a.toNat - b.toNat, by unfold Within at h; omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [wordAddress _ _ (by have bound := a.isLt; unfold Within at h; omega)]
    unfold Within at h
    omega
  constructor
  · rintro p ⟨i, hi, rfl⟩
    have inside := keptSrc i hi
    change (if (readJob s).mode.toNat = 0 then Within s.regs.rsi.toNat _ _
      else Within s.regs.rdx.toNat _ _) at inside
    rw [extEq, auxEq] at inside
    have zero : (readJob s).mode.toNat = 0 ↔ (readJob s).mode = 0#64 := by
      constructor
      · exact fun h => BitVec.eq_of_toNat_eq h
      · intro h; rw [h]; rfl
    refine .inr (.inr ?_)
    simp only [zero] at inside
    split
    · rename_i mode
      exact fromWithin (by simpa only [if_pos mode, wordAddress src i (by omega)] using inside)
    · rename_i mode
      exact fromWithin (by simpa only [if_neg mode, wordAddress src i (by omega)] using inside)
  · rintro p ⟨i, hi, rfl⟩
    apply fromWithin
    rw [wordAddress _ _ (by omega)]
    simpa only [auxEq] using keptDst i hi

theorem callAccessBounds {base : Val} {s : Cpu} {ext aux : Nat} (e : Entry base s ext aux)
    {a : Access} (seen : a ∈ callAccess s) :
    AccessWithin (Readable s ext aux) (Region s.regs.rdx aux) a := by
  simp only [callAccess, List.mem_append] at seen
  rcases seen with header | body
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp header
    refine ⟨?_, fun _ _ impossible => by cases impossible⟩
    intro p n eq j hj
    exact .inl (descriptorContained eq j hj)
  · simp only [outcomeAccess, List.mem_append, returnAccess] at body
    rcases body with payload | exit
    · cases plan : (callPlan s).2 with
      | none => rw [plan] at payload; cases payload
      | some r =>
        rcases r with ⟨src, dst, count⟩
        rw [plan] at payload
        obtain ⟨readable, writable⟩ := payloadRegions e plan
        exact (payloadAccessBounds _ _ _ _ payload).mono readable writable
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at exit
      rcases exit with rfl | rfl
      · exact quietWithin _ _
      · refine ⟨?_, fun _ _ impossible => by cases impossible⟩
        intro p n eq j hj
        cases Option.some.inj eq
        exact .inr (.inl ⟨j, hj, rfl⟩)

private theorem validationLength (j : WordJob) : (validationSites j).length ≤ 32 := by
  unfold validationSites destinationSites selectionSites sourceSites modeSites overlapSites
  repeat' split
  all_goals decide

theorem callLength (s : Cpu) : (callSites s).length ≤ 38 + 8 * (readJob s).count.toNat := by
  have head := validationLength (readJob s)
  have countWord {src dst n : Word} (plan : (callPlan s).2 = some (src, dst, n)) :
      n = (readJob s).count := by
    unfold callPlan wordPlan at plan
    repeat' split at plan
    all_goals first | cases plan; rfl | contradiction
  unfold callSites outcomeSites
  cases eq : (callPlan s).2 with
  | none =>
    change ((validationSites (readJob s)) ++ (if (callPlan s).1 = 1 then [50, 51] else [52, 53])).length ≤ _
    by_cases h : (callPlan s).1 = 1 <;> simp [h] <;> omega
  | some r =>
    rcases r with ⟨src, dst, n⟩
    have count := countWord eq
    change ((validationSites (readJob s)) ++ (payloadSites n.toNat ++ [48, 49])).length ≤ _
    simp only [List.length_append, payloadSites, List.length_cons, List.length_nil]
    have wordLen : (List.replicate (n.toNat / 8) (passSites true)).flatten.length = (n.toNat / 8) * 8 := by simp [passSites, wordBody]
    have byteLen : (List.replicate (n.toNat % 8) (passSites false)).flatten.length = (n.toNat % 8) * 8 := by simp [passSites, byteBody]
    rw [wordLen, byteLen, count]
    omega

end Libp2p.Copy.X86_64
