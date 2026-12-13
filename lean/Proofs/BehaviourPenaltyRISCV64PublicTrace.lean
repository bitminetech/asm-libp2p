import Proofs.BehaviourPenaltyRISCV64Control

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 100000

/-- Registers whose values may be read before overwrite from an interior site. -/
def liveIndices : Nat → List Nat
  | 4 => [11, 13]
  | 6 => [11, 12, 13]
  | 10 | 12 => [11, 12, 13, 14]
  | 16 | 24 | 34 | 58 | 60 | 64 | 68 => [11, 12, 13, 14, 15]
  | 20 | 38 => [5, 11, 12, 13, 14, 15]
  | 26 => [12, 13, 14]
  | 30 | 286 => [12]
  | 32 | 288 | 332 => [12, 13]
  | 42 | 46 => [5, 11, 12, 14, 15]
  | 50 | 54 => [11, 12, 14, 15]
  | 66 | 70 => [11, 12, 13, 14, 15, 31]
  | 74 | 78 | 80 | 82 | 84 => [11, 12, 13, 14, 15, 16, 31]
  | 88 => [11, 12, 13, 14, 15, 16, 17, 31]
  | 92 | 100 | 110 | 114 | 120 => [5, 12, 13, 14, 15, 16, 17, 31]
  | 96 | 104 | 108 => [5, 6, 12, 13, 14, 15, 16, 17, 31]
  | 116 | 124 | 128 | 130 => [12, 13, 14, 15, 16, 17, 31]
  | 134 => [12, 13, 14, 15, 16, 17]
  | 138 => [7, 12, 14, 15, 16, 17]
  | 142 | 146 | 148 | 156 | 160 | 174 | 180 | 186 => [6, 7, 12, 15, 16, 17]
  | 150 | 152 => [5, 6, 7, 12, 15, 16, 17]
  | 158 => [6, 7, 12, 16, 17]
  | 162 | 166 | 170 | 188 | 190 | 192 => [6, 7, 12, 15, 16, 17, 28]
  | 176 => [5, 6, 7, 12, 16, 17]
  | 178 => [5, 6, 7, 12, 15, 17]
  | 182 => [5, 7, 12, 15, 16, 17]
  | 184 => [5, 6, 7, 12, 15, 16]
  | 196 | 200 => [5, 6, 7, 12, 15, 17, 28]
  | 204 | 208 | 212 | 216 | 220 => [5, 6, 7, 12, 15, 17, 28, 29]
  | 224 => [6, 7, 12, 15, 17, 28, 29]
  | 228 | 230 | 234 => [6, 7, 12, 15, 17, 28]
  | 238 | 264 => [6, 12, 15, 17, 28]
  | 240 | 248 | 260 | 262 | 268 | 272 | 280 | 282 | 284 | 290 | 302 | 314 | 318 | 320 | 322 => [6, 12, 15, 28]
  | 244 | 252 | 256 | 276 | 294 | 298 | 306 | 310 | 312 => [5, 6, 12, 15, 28]
  | 326 | 328 => [12, 13, 28]
  | _ => []

def indexOf : regidx → Nat
  | .Regidx bits => bits.toNat

def ready (atPC : Nat) (r : regidx) : Prop := indexOf r = 0 ∨ indexOf r ∈ liveIndices atPC

instance (atPC : Nat) (r : regidx) : Decidable (ready atPC r) :=
  inferInstanceAs (Decidable (indexOf r = 0 ∨ indexOf r ∈ liveIndices atPC))

def agree (offset : Nat) (s t : ScalarState) : Prop :=
  ∀ r, ready offset r → s.read r = t.read r

private def registersOf : instruction → Option (List regidx × Option Nat)
  | .RTYPE (r, l, d, _) => some ([l,r], some (indexOf d))
  | .ITYPE (_, r, d, _) | .SHIFTIOP (_, r, d, _) => some ([r], some (indexOf d))
  | .UTYPE (_, d, .LUI) => some ([], some (indexOf d))
  | .BTYPE (_, r, l, _) => some ([l,r], none)
  | .JAL (_, d) => if d == zreg then some ([], none) else none
  | _ => none

private def observedMiddle (site : Site) : Bool :=
  if 4 ≤ site.offset ∧ site.offset < 332 then
    match registersOf site.scalar with
    | none => false
    | some (reads, writes) =>
      reads.all (fun r => decide (ready site.offset r)) &&
      (successorOffsets site).all (fun next =>
        decide (4 ≤ next ∧ next ≤ 332) &&
        (liveIndices next).all (fun r => decide (some r = writes ∨ r ∈ liveIndices site.offset)))
  else true

private theorem checked_flow : scalarSites.all observedMiddle = true := by decide +kernel

private theorem checked_site {site : Site} (member : site ∈ scalarSites)
    (bounds : 4 ≤ site.offset ∧ site.offset < 332) {rs : List regidx} {w : Option Nat}
    (shape : registersOf site.scalar = some (rs,w)) :
    (∀ r ∈ rs, ready site.offset r) ∧
      ∀ next ∈ successorOffsets site, 4 ≤ next ∧ next ≤ 332 ∧
        ∀ r ∈ liveIndices next, some r = w ∨ r ∈ liveIndices site.offset := by
  have h := List.all_eq_true.mp checked_flow site member
  simp only [observedMiddle, if_pos bounds, shape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun next hn => ⟨(h.2 next hn).1.1, (h.2 next hn).1.2, (h.2 next hn).2⟩⟩

private theorem after_register (s t : ScalarState) (before after : Nat) (dst : regidx) (value : Word)
    (same : agree before s t)
    (lift : ∀ r ∈ liveIndices after, some r = some (indexOf dst) ∨ r ∈ liveIndices before) :
    agree after (s.write dst value) (t.write dst value) := by
  intro r allowed
  by_cases eq : (dst == r) = true
  · simp only [ScalarState.read, ScalarState.write, eq, if_true]
  · have changed : indexOf r ≠ indexOf dst := by
      cases r with
      | Regidx i =>
        cases dst with
        | Regidx d =>
          intro h
          have hd : i = d := BitVec.eq_of_toNat_eq h
          subst d
          exact eq (by change (i == i) = true; exact beq_self_eq_true i)
    have nr := fun h => changed (Option.some.inj h)
    have safe : ready before r := allowed.elim Or.inl (fun live => Or.inr ((lift (indexOf r) live).resolve_left nr))
    have stable (x : ScalarState) : (x.write dst value).read r = x.read r := by
      simp only [ScalarState.read, ScalarState.write, eq, Bool.false_eq_true, if_false]
    rw [stable,stable]
    exact same r safe

private theorem after_branch (s t : ScalarState) (before after : Nat)
    (same : agree before s t)
    (lift : ∀ r ∈ liveIndices after, some r = none ∨ r ∈ liveIndices before) :
    agree after s t := by
  intro r ok
  exact same r (ok.elim Or.inl (fun live => Or.inr ((lift _ live).resolve_left (by simp))))

private theorem step_agrees {site : Site} {s t : ScalarState}
    (member : site ∈ scalarSites) (bound : 4 ≤ site.offset ∧ site.offset < 332)
    (same : agree site.offset s t) :
    ∃ next u v, 4 ≤ next ∧ next ≤ 332 ∧ scalarStep site s = some (.offset next,u) ∧
      scalarStep site t = some (.offset next,v) ∧ agree next u v := by
  have allowed := List.all_eq_true.mp checked_flow site member
  simp only [observedMiddle, if_pos bound] at allowed
  cases form : site.scalar <;> simp only [form, registersOf, Bool.false_eq_true, reduceCtorEq] at allowed
  all_goals
    try contradiction
  case RTYPE params =>
    rcases params with ⟨r,l,d,op⟩
    have ⟨read, follow⟩ := checked_site member bound (show registersOf site.scalar = some ([l,r], some (indexOf d)) by rw [form]; rfl)
    let word := registerResult op (s.read l) (s.read r)
    have value : registerResult op (t.read l) (t.read r) = word := by
      rw [← same l (read l (by simp)), ← same r (read r (by simp))]
    let next := site.offset + site.encoding.width
    have edge : next ∈ successorOffsets site := by simp [successorOffsets, form, next]
    obtain ⟨lo,hi,flows⟩ := follow next edge
    refine ⟨next, s.write d word, t.write d word, lo,hi, ?_, ?_, after_register s t _ _ d word same flows⟩
    · simp only [scalarStep, form, word, next]
    · simp only [scalarStep, form, value, next]
  case ITYPE params =>
    rcases params with ⟨imm,r,d,op⟩
    have ⟨read, follow⟩ := checked_site member bound (show registersOf site.scalar = some ([r], some (indexOf d)) by rw [form]; rfl)
    let word := immediateResult op (s.read r) imm
    have value : immediateResult op (t.read r) imm = word := by rw [← same r (read r (by simp))]
    let next := site.offset + site.encoding.width
    obtain ⟨lo,hi,flows⟩ := follow next (by simp [successorOffsets, form, next])
    refine ⟨next, s.write d word, t.write d word, lo,hi, ?_, ?_, after_register s t _ _ d word same flows⟩
    · simp only [scalarStep, form, word, next]
    · simp only [scalarStep, form, value, next]
  case SHIFTIOP params =>
    rcases params with ⟨imm,r,d,op⟩
    have ⟨read, follow⟩ := checked_site member bound (show registersOf site.scalar = some ([r], some (indexOf d)) by rw [form]; rfl)
    let word := shiftResult op (s.read r) imm
    have value : shiftResult op (t.read r) imm = word := by rw [← same r (read r (by simp))]
    let next := site.offset + site.encoding.width
    obtain ⟨lo,hi,flows⟩ := follow next (by simp [successorOffsets, form, next])
    refine ⟨next, s.write d word, t.write d word, lo,hi, ?_, ?_, after_register s t _ _ d word same flows⟩
    · simp only [scalarStep, form, word, next]
    · simp only [scalarStep, form, value, next]
  case UTYPE params =>
    rcases params with ⟨imm,d,op⟩
    cases op <;> simp at allowed
    · have ⟨_, follow⟩ := checked_site member bound (show registersOf site.scalar = some ([], some (indexOf d)) by rw [form]; rfl)
      let word : Word := sign_extend (m := 64) (imm ++ 0#12)
      let next := site.offset + site.encoding.width
      obtain ⟨lo,hi,flows⟩ := follow next (by simp [successorOffsets, form, next])
      refine ⟨next, s.write d word, t.write d word, lo,hi, ?_, ?_, after_register s t _ _ d word same flows⟩
      · simp only [scalarStep, form, word, next]
      · simp only [scalarStep, form, word, next]
  case BTYPE params =>
    rcases params with ⟨imm,r,l,op⟩
    have ⟨read, follow⟩ := checked_site member bound (show registersOf site.scalar = some ([l,r], none) by rw [form]; rfl)
    have condition : branchTaken op (t.read l) (t.read r) = branchTaken op (s.read l) (s.read r) := by
      rw [← same l (read l (by simp)), ← same r (read r (by simp))]
    let next := if branchTaken op (s.read l) (s.read r) then (Int.ofNat site.offset + imm.toInt).toNat
      else site.offset + site.encoding.width
    have edge : next ∈ successorOffsets site := by
      simp only [successorOffsets, form]
      unfold next
      split <;> simp
    obtain ⟨lo,hi,flows⟩ := follow next edge
    refine ⟨next, s, t, lo,hi, ?_, ?_, after_branch s t _ _ same flows⟩
    · simp only [scalarStep, form, next]
    · simp only [scalarStep, form, condition, next]
  case JAL params =>
    rcases params with ⟨imm,d⟩
    by_cases z : (d == zreg) = true
    · have ⟨_, follow⟩ := checked_site member bound (show registersOf site.scalar = some ([], none) by simp [form,registersOf,z])
      let next := (Int.ofNat site.offset + imm.toInt).toNat
      obtain ⟨lo,hi,flows⟩ := follow next (by simp [successorOffsets, form, next])
      refine ⟨next, s,t, lo,hi, ?_, ?_, after_branch s t _ _ same flows⟩
      · simp only [scalarStep, form, if_pos z, next]
      · simp only [scalarStep, form, if_pos z, next]
    · simp [z] at allowed

theorem same_middle_path {offset fuel : Nat} {s t u : ScalarState} {path : List Nat}
    (bounds : 4 ≤ offset ∧ offset ≤ 332) (same : agree offset s t)
    (run : runUntil 332 fuel offset s = some (path,u)) :
    ∃ v, runUntil 332 fuel offset t = some (path,v) := by
  induction fuel generalizing offset s t path with
  | zero =>
    by_cases stop : offset = 332
    · subst offset
      rw [runUntil_done] at run ⊢
      exact ⟨t, congrArg (fun x => some (x,t)) (congrArg Prod.fst (Option.some.inj run))⟩
    · simp [runUntil, stop] at run
  | succ fuel ih =>
    by_cases stop : offset = 332
    · subst offset
      rw [runUntil_done] at run ⊢
      exact ⟨t, congrArg (fun x => some (x,t)) (congrArg Prod.fst (Option.some.inj run))⟩
    · cases read : siteAt offset with
      | none => simp [runUntil, stop, read] at run
      | some site =>
        have member := List.mem_of_find?_eq_some read
        have ff := List.find?_some read
        have off : site.offset = offset := beq_iff_eq.mp ff
        obtain ⟨next,x,y,lo,hi,hs,ht,agrees⟩ :=
          step_agrees member (by omega) (off ▸ same)
        rw [runUntil_step stop read hs] at run
        cases tail : runUntil 332 fuel next x with
        | none => simp [tail] at run
        | some pair =>
          obtain ⟨qs,last⟩ := pair
          rw [tail] at run
          change some (site.offset :: qs,last) = some (path,u) at run
          obtain ⟨rfl,rfl⟩ := Option.some.inj run
          obtain ⟨v,both⟩ := ih ⟨lo,hi⟩ agrees tail
          refine ⟨v, ?_⟩
          rw [runUntil_step stop read ht,both]
          rfl

theorem input_agree (s t : ScalarState)
    (count : s.read (.Regidx 11) = t.read (.Regidx 11))
    (old : s.read (.Regidx 13) = t.read (.Regidx 13)) : agree 4 s t := by
  intro r h
  cases r with
  | Regidx bits =>
    change bits.toNat = 0 ∨ bits.toNat ∈ [11,13] at h
    rcases h with h | h
    · have z : bits = 0#5 := BitVec.eq_of_toNat_eq h
      subst bits
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · have w : bits = 11#5 := BitVec.eq_of_toNat_eq h
        subst bits
        exact count
      · have w : bits = 13#5 := BitVec.eq_of_toNat_eq h
        subst bits
        exact old

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.same_middle_path
