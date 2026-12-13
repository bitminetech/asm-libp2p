import Proofs.DecayRISCV64Retire
import Proofs.DecayRISCV64Control
import Reference.Decay

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM

structure ScalarState where
  regs : regidx → Word
  readWord : Word → Word
  store : Option (Word × Word) := none
  flags : BitVec 5 := 0

def ScalarState.read (s : ScalarState) (r : regidx) : Word :=
  if r == zreg then 0 else s.regs r

def ScalarState.write (s : ScalarState) (r : regidx) (value : Word) : ScalarState :=
  { s with regs := fun q => if r == q then value else s.regs q }

inductive StepTarget where
  | offset (offset : Nat)
  | link (address : Word)

def scalarStep (site : Site) (s : ScalarState) : Option (StepTarget × ScalarState) :=
  let fall := site.offset + site.encoding.width
  let advance := fun t => some (.offset fall, t)
  match site.scalar with
  | .RTYPE (rhs, lhs, dst, op) =>
    advance (s.write dst (registerResult op (s.read lhs) (s.read rhs)))
  | .ITYPE (imm, src, dst, op) => advance (s.write dst (immediateResult op (s.read src) imm))
  | .SHIFTIOP (imm, src, dst, op) => advance (s.write dst (shiftResult op (s.read src) imm))
  | .UTYPE (imm, dst, .LUI) => advance (s.write dst (sign_extend (m := 64) (imm ++ 0#12)))
  | .MUL (rhs, lhs, dst, op) =>
    match op.result_part, op.signed_rs1, op.signed_rs2 with
    | .High, .Unsigned, .Unsigned =>
      advance (s.write dst (BitVec.ofNat 64 ((s.read lhs).toNat * (s.read rhs).toNat / 2^64)))
    | .Low, .Signed, .Signed => advance (s.write dst (s.read lhs * s.read rhs))
    | _, _, _ => none
  | .BTYPE (imm, rhs, lhs, op) =>
    some (.offset (if branchTaken op (s.read lhs) (s.read rhs) then
      (Int.ofNat site.offset + imm.toInt).toNat else fall), s)
  | .JAL (imm, dst) =>
    if dst == zreg then some (.offset (Int.ofNat site.offset + imm.toInt).toNat, s) else none
  | .LOAD (imm, src, dst, false, 8) =>
    if imm = 0 then advance (s.write dst (s.readWord (s.read src))) else none
  | .STORE (imm, src, dst, 8) =>
    if imm = 0 then advance { s with store := some (s.read dst, s.read src) } else none
  | .CSRReg (selector, src, dst, .CSRRS) =>
    if selector = 1#12 ∧ dst == zreg then
      advance { s with flags := s.flags ||| (s.read src).setWidth 5 }
    else none
  | .JALR (imm, src, dst) =>
    if imm = 0 ∧ dst == zreg then some (.link (s.read src &&& ~~~1#64), s)
    else none
  | _ => none

def runScalar (program : List Site) (remaining offset : Nat) (s : ScalarState) :
    Option (List Nat × Word × ScalarState) :=
  match remaining with
  | 0 => none
  | remaining + 1 => do
    let site ← program.find? fun site => site.offset == offset
    let (target, after) ← scalarStep site s
    match target with
    | .offset next =>
      let (path, back, final) ← runScalar program remaining next after
      pure (site.offset :: path, back, final)
    | .link back => pure ([site.offset], back, after)

def runUntil (program : List Site) (stop : Nat) (remaining offset : Nat) (s : ScalarState) :
    Option (List Nat × ScalarState) :=
  if offset = stop then some ([], s)
  else match remaining with
  | 0 => none
  | remaining + 1 => do
    let site ← program.find? fun site => site.offset == offset
    let (target, after) ← scalarStep site s
    match target with
    | .offset next =>
      let (path, final) ← runUntil program stop remaining next after
      pure (site.offset :: path, final)
    | .link _ => none

@[simp] theorem runUntil_done (program : List Site) (stop remaining : Nat) (s : ScalarState) :
    runUntil program stop remaining stop s = some ([], s) := by
  rw [runUntil.eq_def, if_pos rfl]

theorem runUntil_step {program : List Site} {stop remaining offset : Nat} {s t : ScalarState}
    {site : Site} {next : Nat} (different : offset ≠ stop)
    (fetched : program.find? (fun atSite => atSite.offset == offset) = some site)
    (step : scalarStep site s = some (.offset next, t)) :
    runUntil program stop (remaining + 1) offset s =
      (runUntil program stop remaining next t).map (fun (path, final) => (site.offset :: path, final)) := by
  rw [runUntil]
  simp [different, fetched, step, Option.map]
  cases runUntil program stop remaining next t <;> rfl

theorem scalar_successor {site : Site} {s t : ScalarState} {next : Nat}
    (step : scalarStep site s = some (.offset next, t)) :
    next ∈ successorOffsets site := by
  unfold scalarStep at step
  split at step <;> rename_i shape
  all_goals simp only [successorOffsets, shape]
  all_goals try split at step
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at step
  all_goals
    injection step.1 with equal
    simp [← equal]

theorem scalar_return {site : Site} {s t : ScalarState} {back : Word}
    (step : scalarStep site s = some (.link back, t)) : successorOffsets site = [] := by
  unfold scalarStep at step
  split at step <;> rename_i shape
  all_goals simp only [successorOffsets, shape]
  all_goals try split at step
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq, false_and] at step

private def emptyScalar : ScalarState :=
  { regs := fun _ => 0, readWord := fun _ => 0 }

private theorem scalar_form_invariant (site : Site) (s t : ScalarState) :
    (scalarStep site s).isSome = (scalarStep site t).isSome := by
  unfold scalarStep
  split <;> first | rfl | split <;> simp_all

set_option maxRecDepth 4096 in
private theorem allScalarSites : sites.all (fun site => (scalarStep site emptyScalar).isSome) = true := by
  decide +kernel

private theorem nextScalar {site : Site} (member : site ∈ sites) (s : ScalarState) :
    ∃ step, scalarStep site s = some step := by
  have available : (scalarStep site s).isSome = true :=
    (scalar_form_invariant site s emptyScalar).trans (List.all_eq_true.mp allScalarSites site member)
  cases h : scalarStep site s with
  | none => simp [h] at available
  | some step => exact ⟨step, rfl⟩

theorem runScalar_total (remaining : Nat) {offset : Nat} (s : ScalarState)
    (existsSite : ∃ loc ∈ sites, loc.offset = offset) (fuel : rankAt offset ≤ remaining) :
    ∃ path back final, runScalar sites remaining offset s = some (path, back, final) ∧
      LinkedTrace offset path := by
  induction remaining generalizing offset s with
  | zero =>
    obtain ⟨loc, member, rfl⟩ := existsSite
    have positive := (rank_bounds member).1
    omega
  | succ remaining ih =>
    have available : (sites.find? (fun site => site.offset == offset)).isSome = true := by
      rw [List.isSome_find?]
      obtain ⟨loc, member, equal⟩ := existsSite
      exact List.any_eq_true.mpr ⟨loc, member, beq_iff_eq.mpr equal⟩
    cases located : sites.find? (fun site => site.offset == offset) with
    | none => simp [located] at available
    | some site =>
      have member := List.mem_of_find?_eq_some located
      have origin : site.offset = offset := beq_iff_eq.mp (List.find?_some (p := fun loc : Site => loc.offset == offset) located)
      obtain ⟨⟨target, t⟩, step⟩ := nextScalar member s
      cases target with
      | offset next =>
        have successor := scalar_successor step
        have edge := successor_rank member successor
        rw [← origin] at fuel
        have shorter : rankAt next ≤ remaining := by omega
        obtain ⟨path, back, final, execution, trace⟩ := ih t edge.1 shorter
        refine ⟨site.offset :: path, back, final, ?_, origin ▸ .step member successor trace⟩
        simp [runScalar, located, step, execution]
      | link back =>
        refine ⟨[site.offset], back, t, ?_, origin ▸ .last member (scalar_return step)⟩
        simp [runScalar, located, step]

set_option maxRecDepth 4096 in
theorem runScalar_entry (s : ScalarState) :
    ∃ path back final, runScalar sites 130 0 s = some (path, back, final) ∧
      LinkedTrace 0 path ∧ path.length ≤ 130 := by
  have member : (sites0[0]'(by decide)) ∈ sites := by simp [sites, sites0]
  have start : (sites0[0]'(by decide)).offset = 0 := rfl
  obtain ⟨path, back, final, result, trace⟩ :=
    runScalar_total 130 s ⟨_, member, start⟩ (Nat.le_of_eq rank_entry)
  exact ⟨path, back, final, result, trace, entryTrace_length trace⟩

end Libp2p.Decay.RISCV64
