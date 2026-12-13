import Proofs.DecayRISCV64Scalar
import Requirements.DecayRISCV64Equal

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

set_option maxRecDepth 4096

-- Registers with values determined by the three public loaded words at each site.
private def readyMask : Nat → Nat
  | 10 => 0x1061
  | 14 | 16 | 18 => 0x3061
  | 22 | 24 => 0x7061
  | 28 | 30 | 32 | 36 | 38 | 42 => 0xf061
  | 46 => 0x1f061
  | 48 | 52 | 56 | 58 | 438 | 442 | 444 | 448 | 452 | 454 | 458 | 462 | 466 | 470 | 472 | 476 | 480 | 484 | 488 | 490 | 494 | 498 | 500 | 502 | 504 | 508 | 512 | 546 => 0x3f061
  | 62 | 64 | 66 | 68 | 72 | 74 | 76 | 78 | 82 | 86 | 90 | 94 | 98 | 102 | 446 | 516 | 518 | 522 | 526 | 530 | 534 | 538 | 540 | 542 => 0x3f0e1
  | 106 | 110 => 0x1003f0e1
  | 112 => 0x3003f0e1
  | 116 | 120 | 122 | 124 => 0x7003f0e1
  | 128 | 132 | 134 | 138 | 142 | 146 | 148 | 150 | 154 | 158 | 160 | 162 | 166 | 170 | 172 | 174 | 178 | 182 | 184 | 186 | 190 | 194 | 196 | 198 | 200 | 204 | 208 | 212 | 214 | 218 | 222 | 226 | 230 | 234 | 238 | 242 | 246 | 250 | 254 | 258 | 262 | 264 | 268 | 270 | 274 | 278 | 282 | 286 | 288 | 292 | 296 | 300 | 302 | 304 | 308 | 312 | 316 | 318 | 322 | 326 | 330 | 334 | 338 | 342 | 346 | 350 | 354 | 356 | 358 | 362 | 366 | 370 | 372 | 376 | 380 | 382 | 384 | 386 | 390 | 394 | 398 | 400 | 404 | 408 | 412 | 414 | 418 | 420 | 424 | 426 | 430 | 434 | 436 => 0xf003f0e1
  | _ => 0

private def ready (offset : Nat) (r : regidx) : Bool :=
  match r with | .Regidx i => (readyMask offset).testBit i.toNat

private def reads : instruction → List regidx
  | .RTYPE (rhs, lhs, _, _) | .MUL (rhs, lhs, _, _) | .BTYPE (_, rhs, lhs, _) => [lhs, rhs]
  | .ITYPE (_, src, _, _) | .SHIFTIOP (_, src, _, _) => [src]
  | _ => []

private def writes : instruction → regidx
  | .RTYPE (_, _, dst, _) | .MUL (_, _, dst, _) | .ITYPE (_, _, dst, _)
  | .SHIFTIOP (_, _, dst, _) | .UTYPE (_, dst, _) => dst
  | _ => zreg

private def scalarMiddle : instruction → Bool
  | .RTYPE _ | .ITYPE _ | .SHIFTIOP _ | .UTYPE _ | .MUL _ | .BTYPE _ | .JAL _ => true
  | _ => false

private def dataflowCheck (site : Site) : Bool :=
  if 10 ≤ site.offset ∧ site.offset < 546 then
    scalarMiddle site.scalar && (reads site.scalar).all (ready site.offset) &&
      (successorOffsets site).all fun next =>
        (List.range 32).all fun n =>
          let r := regidx.Regidx (BitVec.ofNat 5 n)
          !ready next r || ready site.offset r || r == writes site.scalar
  else true

private theorem dataflow_checked : sites.all dataflowCheck = true := by decide +kernel

private def Agree (pc : Nat) (s t : ScalarState) : Prop :=
  ∀ r, ready pc r = true → s.read r = t.read r

private theorem check_site {site : Site} (member : site ∈ sites)
    (inside : 10 ≤ site.offset ∧ site.offset < 546) :
    scalarMiddle site.scalar = true ∧ (∀ r ∈ reads site.scalar, ready site.offset r = true) ∧
      ∀ next ∈ successorOffsets site, ∀ r, ready next r = true →
        ready site.offset r = true ∨ r == writes site.scalar := by
  have checked := List.all_eq_true.mp dataflow_checked site member
  simp only [dataflowCheck, if_pos inside, Bool.and_eq_true, List.all_eq_true] at checked
  refine ⟨checked.1.1, checked.1.2, ?_⟩
  intro next edge r enabled
  cases r with
  | Regidx i =>
    have result := checked.2 next edge i.toNat (List.mem_range.mpr i.isLt)
    rw [BitVec.ofNat_toNat] at result
    simpa [enabled, Bool.or_eq_true] using result

private theorem write_agree {site : Site} {next : Nat} {s t : ScalarState}
    (agree : Agree site.offset s t)
    (transfer : ∀ r, ready next r = true → ready site.offset r = true ∨ r == writes site.scalar)
    {dst : regidx} (dest : writes site.scalar = dst) (value : Word) :
    Agree next (s.write dst value) (t.write dst value) := by
  intro r enabled
  have cases := transfer r enabled
  by_cases equal : dst == r
  · simp [ScalarState.read, ScalarState.write, equal]
  · have same : ready site.offset r = true := by
      rcases cases with h | h
      · exact h
      · rw [dest] at h
        exact False.elim (equal (by
          cases dst with | Regidx d =>
            cases r with | Regidx k =>
              change (d == k) = true
              change (k == d) = true at h
              rw [BEq.comm]
              exact h))
    have readsEqual := agree r same
    simpa [ScalarState.read, ScalarState.write, equal] using readsEqual

private theorem unchanged_agree {site : Site} {next : Nat} {s t : ScalarState}
    (agree : Agree site.offset s t)
    (transfer : ∀ r, ready next r = true → ready site.offset r = true ∨ r == writes site.scalar)
    (dest : writes site.scalar = zreg) : Agree next s t := by
  intro r enabled
  rcases transfer r enabled with h | h
  · exact agree r h
  · rw [dest] at h
    simp [ScalarState.read, h]

private theorem step_agree {site : Site} (member : site ∈ sites)
    (inside : 10 ≤ site.offset ∧ site.offset < 546)
    {s t after : ScalarState} {next : Nat} (agrees : Agree site.offset s t)
    (step : scalarStep site s = some (.offset next, after)) :
    ∃ consequent, scalarStep site t = some (.offset next, consequent) ∧
      Agree next after consequent := by

  obtain ⟨allowed, readReady, follow⟩ := check_site member inside
  have transfer := follow next (scalar_successor step)
  have equal : ∀ r ∈ reads site.scalar, s.read r = t.read r :=
    fun r used => agrees r (readReady r used)
  unfold scalarStep at step ⊢
  split at step <;> rename_i shape
  all_goals simp only [shape, scalarMiddle, Bool.false_eq_true] at allowed
  all_goals simp only [shape] at equal ⊢
  case h_1 _ rhs lhs dst op =>
    rw [← equal lhs (by simp [reads]), ← equal rhs (by simp [reads])]
    obtain ⟨rfl, rfl⟩ := Option.some.inj step
    exact ⟨_, rfl, write_agree agrees transfer (by rw [shape]; rfl) _⟩
  case h_2 _ imm src dst op =>
    rw [← equal src (by simp [reads])]
    obtain ⟨rfl, rfl⟩ := Option.some.inj step
    exact ⟨_, rfl, write_agree agrees transfer (by rw [shape]; rfl) _⟩
  case h_3 _ imm src dst op =>
    rw [← equal src (by simp [reads])]
    obtain ⟨rfl, rfl⟩ := Option.some.inj step
    exact ⟨_, rfl, write_agree agrees transfer (by rw [shape]; rfl) _⟩
  case h_4 _ imm dst =>
    obtain ⟨rfl, rfl⟩ := Option.some.inj step
    exact ⟨_, rfl, write_agree agrees transfer (by rw [shape]; rfl) _⟩
  case h_5 _ rhs lhs dst op =>
    rw [← equal lhs (by simp [reads]), ← equal rhs (by simp [reads])]
    rcases op with ⟨part, a, b⟩
    cases part <;> cases a <;> cases b <;> try contradiction
    all_goals
      obtain ⟨rfl, rfl⟩ := Option.some.inj step
      exact ⟨_, rfl, write_agree agrees transfer (by rw [shape]; rfl) _⟩
  case h_6 _ imm rhs lhs op =>
    rw [← equal lhs (by simp [reads]), ← equal rhs (by simp [reads])]
    obtain ⟨rfl, rfl⟩ := Option.some.inj step
    exact ⟨_, rfl, unchanged_agree agrees transfer (by rw [shape]; rfl)⟩
  case h_7 _ imm dst =>
    by_cases test : (dst == zreg) = true
    · simp only [if_pos test] at step ⊢
      obtain ⟨rfl, rfl⟩ := Option.some.inj step
      exact ⟨_, rfl, unchanged_agree agrees transfer (by rw [shape]; rfl)⟩
    · simp only [if_neg test, reduceCtorEq] at step
  case h_12 => contradiction

theorem middle_observation {site : Site} (member : site ∈ sites)
    (inside : 10 ≤ site.offset ∧ site.offset < 546) (c : Call) (s : Machine) :
    observed c site s = publicObservation c site := by
  obtain ⟨legal, _, _⟩ := check_site member inside
  have h0 : site.offset ≠ 0 := by omega
  have h4 : site.offset ≠ 4 := by omega
  have h8 : site.offset ≠ 8 := by omega
  have h550 : site.offset ≠ 550 := by omega
  have noData : observedData s site.scalar = none := by
    unfold observedData
    split <;> rename_i shape
    · simp [shape, scalarMiddle] at legal
    · simp [shape, scalarMiddle] at legal
    · rfl
  unfold observed publicObservation
  rw [noData]
  simp only [publicData, if_neg h0, if_neg h4, if_neg h8, if_neg h550]

private theorem edge_inside {site : Site} (member : site ∈ sites)
    (inside : 10 ≤ site.offset ∧ site.offset < 546) {next : Nat}
    (edge : next ∈ successorOffsets site) : 10 ≤ next ∧ next ≤ 546 := by
  let check := fun q : Site => if 10 ≤ q.offset ∧ q.offset < 546 then
    (successorOffsets q).all (fun n => decide (10 ≤ n ∧ n ≤ 546)) else true
  have complete : sites.all check = true := by decide +kernel
  have verified := List.all_eq_true.mp complete site member
  exact of_decide_eq_true (List.all_eq_true.mp (by simpa only [check, if_pos inside] using verified) next edge)

private theorem run_agree {offset fuel : Nat} {path : List Nat} {s t after : ScalarState}
    (interior : 10 ≤ offset ∧ offset ≤ 546)
    (agrees : Agree offset s t) (run : runUntil sites 546 fuel offset s = some (path, after)) :
    ∃ consequent, runUntil sites 546 fuel offset t = some (path, consequent) := by
  induction fuel generalizing offset s t after path with
  | zero =>
    by_cases done : offset = 546
    · subst offset
      obtain ⟨rfl, rfl⟩ := Option.some.inj (by simpa only [runUntil_done] using run)
      exact ⟨t, runUntil_done _ _ _ _⟩
    · simp [runUntil.eq_def, done] at run
  | succ fuel ih =>
    by_cases done : offset = 546
    · subst offset
      obtain ⟨rfl, rfl⟩ := Option.some.inj (by simpa only [runUntil_done] using run)
      exact ⟨t, runUntil_done _ _ _ _⟩
    · have progress : offset < 546 := by omega
      have live := run
      rw [runUntil.eq_def, if_neg done] at run
      cases found : sites.find? (fun site => site.offset == offset) with
      | none => simp [found] at run
      | some site =>
        have member := List.mem_of_find?_eq_some found
        have foundOffset := List.find?_some found
        have off : site.offset = offset := beq_iff_eq.mp foundOffset
        have atSite : 10 ≤ site.offset ∧ site.offset < 546 := by rw [off]; omega
        cases steppedEq : scalarStep site s with
        | none => simp [found, steppedEq] at run
        | some stepped =>
          rcases stepped with ⟨target, state⟩
          cases target with
          | link address => simp [found, steppedEq] at run
          | offset next =>
            obtain ⟨paired, step, agreeNext⟩ :=
              step_agree member atSite (by rw [off]; exact agrees) steppedEq
            have bounds := edge_inside member atSite (scalar_successor steppedEq)
            cases tail : runUntil sites 546 fuel next state with
            | none => simp [found, steppedEq, tail] at run
            | some result =>
              rcases result with ⟨rest, finish⟩
              rw [runUntil_step done found steppedEq, tail] at live
              have same : site.offset :: rest = path := congrArg Prod.fst (Option.some.inj live)
              obtain ⟨last, linked⟩ := ih bounds agreeNext tail
              exact ⟨last, by rw [runUntil_step done found step, linked]; simp [same]⟩

theorem public_path {s t after : ScalarState} {path : List Nat} {fuel : Nat}
    (a : s.read (.Regidx 5) = t.read (.Regidx 5))
    (b : s.read (.Regidx 6) = t.read (.Regidx 6))
    (cut : s.read (.Regidx 12) = t.read (.Regidx 12))
    (run : runUntil sites 546 fuel 10 s = some (path, after)) :
    ∃ consequent, runUntil sites 546 fuel 10 t = some (path, consequent) := by
  refine run_agree (by decide) ?_ run
  have mask : ∀ i : Fin 32, ready 10 (.Regidx (BitVec.ofNat 5 i.val)) = true →
      i.val = 0 ∨ i.val = 5 ∨ i.val = 6 ∨ i.val = 12 := by decide +kernel
  intro r readyReg
  cases r with
  | Regidx i =>
    have eq := mask ⟨i.toNat, i.isLt⟩ (by simpa using readyReg)
    rcases eq with h | h | h | h
    · rw [show i = 0#5 from BitVec.eq_of_toNat_eq h]; rfl
    · rw [show i = 5#5 from BitVec.eq_of_toNat_eq h]; exact a
    · rw [show i = 6#5 from BitVec.eq_of_toNat_eq h]; exact b
    · rw [show i = 12#5 from BitVec.eq_of_toNat_eq h]; exact cut

theorem runUntil_budget {program : List Site} {stop fuel offset : Nat}
    {s t : ScalarState} {path : List Nat}
    (run : runUntil program stop fuel offset s = some (path, t))
    {budget : Nat} (enough : path.length ≤ budget) :
    runUntil program stop budget offset s = some (path, t) := by
  induction fuel generalizing offset s t path budget with
  | zero =>
    by_cases done : offset = stop
    · subst offset; simpa only [runUntil_done] using run
    · simp [runUntil.eq_def, done] at run
  | succ fuel ih =>
    by_cases done : offset = stop
    · subst offset; simpa only [runUntil_done] using run
    · have live := run
      rw [runUntil.eq_def, if_neg done] at run
      cases found : program.find? (fun site => site.offset == offset) with
      | none => simp [found] at run
      | some site =>
        cases stepEq : scalarStep site s with
        | none => simp [found, stepEq] at run
        | some stepped =>
          rcases stepped with ⟨target, state⟩
          cases target with
          | link address => simp [found, stepEq] at run
          | offset next =>
            rw [runUntil_step done found stepEq] at live
            cases trail : runUntil program stop fuel next state with
            | none => simp [trail] at live
            | some result =>
              rcases result with ⟨rest, finish⟩
              rw [trail] at live
              have : some (site.offset :: rest, finish) = some (path, t) := live
              obtain ⟨rfl, rfl⟩ := Option.some.inj this
              cases budget with
              | zero => simp at enough
              | succ budget =>
                rw [runUntil_step done found stepEq, ih trail (by simpa using enough)]
                rfl

theorem runUntil_bound {stop fuel offset : Nat} {s t : ScalarState} {path : List Nat}
    (run : runUntil sites stop fuel offset s = some (path, t)) :
    path.length + rankAt stop ≤ rankAt offset := by
  induction fuel generalizing offset s path with
  | zero =>
    by_cases done : offset = stop
    · subst offset
      rw [runUntil_done] at run
      obtain ⟨rfl, _⟩ := Option.some.inj run
      simp
    · simp [runUntil.eq_def, done] at run
  | succ fuel ih =>
    by_cases done : offset = stop
    · subst offset
      rw [runUntil_done] at run
      obtain ⟨rfl, _⟩ := Option.some.inj run
      simp
    · have live := run
      rw [runUntil.eq_def, if_neg done] at run
      cases found : sites.find? (fun site => site.offset == offset) with
      | none => simp [found] at run
      | some site =>
        cases stepEq : scalarStep site s with
        | none => simp [found, stepEq] at run
        | some stepped =>
          rcases stepped with ⟨target, state⟩
          cases target with
          | link address => simp [found, stepEq] at run
          | offset next =>
            rw [runUntil_step done found stepEq] at live
            cases trail : runUntil sites stop fuel next state with
            | none => simp [trail] at live
            | some result =>
              rcases result with ⟨rest, finish⟩
              rw [trail] at live
              have : some (site.offset :: rest, finish) = some (path, t) := live
              obtain ⟨rfl, rfl⟩ := Option.some.inj this
              have member := List.mem_of_find?_eq_some found
              have atOffset := List.find?_some found
              have shorter := (successor_rank member (scalar_successor stepEq)).2
              rw [beq_iff_eq.mp atOffset] at shorter
              have tail := ih trail
              simp only [List.length_cons]
              omega

theorem middle_budget {fuel : Nat} {s t : ScalarState} {path : List Nat}
    (run : runUntil sites 546 fuel 10 s = some (path, t)) : path.length ≤ 123 := by
  have bound := runUntil_bound run
  rw [show rankAt 10 = 127 by decide +kernel, show rankAt 546 = 4 by decide +kernel] at bound
  omega

end Libp2p.Decay.RISCV64
