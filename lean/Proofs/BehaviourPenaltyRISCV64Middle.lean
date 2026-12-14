import Proofs.BehaviourPenaltyRISCV64Loads

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset applyPeerWrites)

private inductive MiddleOp
  | arithmetic (dst : regidx)
  | branch (imm : BitVec 13) (rhs lhs : regidx) (op : bop)
  | jump (imm : BitVec 21)

private def middleOp : instruction → Option MiddleOp
  | .RTYPE (_, _, dst, _) | .ITYPE (_, _, dst, _) | .SHIFTIOP (_, _, dst, _)
  | .UTYPE (_, dst, .LUI) => some (.arithmetic dst)
  | .BTYPE (imm, rhs, lhs, op) => some (.branch imm rhs lhs op)
  | .JAL (imm, dst) => if dst == zreg then some (.jump imm) else none
  | _ => none

private def interior (n : Nat) : Prop := 4 ≤ n ∧ n < 332

private def nextOK (n : Nat) : Bool := decide (4 ≤ n ∧ n ≤ 332)

private def middleOK (site : Site) : Bool :=
  if 4 ≤ site.offset ∧ site.offset < 332 then
    match middleOp site.scalar with
    | some (.arithmetic dst) =>
      writableGpr dst && !(dst == .Regidx 10) && nextOK (site.offset + site.encoding.width)
    | some (.branch imm _ _ _) =>
      nextOK (site.offset + site.encoding.width) && nextOK (Int.ofNat site.offset + imm.toInt).toNat
    | some (.jump imm) => nextOK (Int.ofNat site.offset + imm.toInt).toNat
    | none => false
  else true

private theorem middle_linked : scalarSites.all middleOK = true := by decide +kernel

private theorem middle_localOK {site : Site} (member : site ∈ scalarSites) (inside : interior site.offset) :
    (match middleOp site.scalar with
    | some (.arithmetic dst) =>
      writableGpr dst && !(dst == .Regidx 10) && nextOK (site.offset + site.encoding.width)
    | some (.branch imm _ _ _) =>
      nextOK (site.offset + site.encoding.width) && nextOK (Int.ofNat site.offset + imm.toInt).toNat
    | some (.jump imm) => nextOK (Int.ofNat site.offset + imm.toInt).toNat
    | none => false) = true := by
  have bound : 4 ≤ site.offset ∧ site.offset < 332 := inside
  simpa only [middleOK, if_pos bound] using List.all_eq_true.mp middle_linked site member

private theorem middle_arithmetic {i : instruction} {dst : regidx}
    (kind : middleOp i = some (.arithmetic dst)) (s : ScalarState) :
    ∃ word, ArithmeticEffect s i dst word := by
  unfold middleOp at kind
  split at kind <;> try simp_all only [Option.some.injEq, MiddleOp.arithmetic.injEq,
    reduceCtorEq]
  all_goals
    first
    | exact ⟨_, .registers _ _ _ _⟩
    | exact ⟨_, .immediate _ _ _ _⟩
    | exact ⟨_, .shift _ _ _ _⟩
    | exact ⟨_, .upper _ _⟩
    | split at kind <;> simp_all only [reduceCtorEq, Option.some.injEq]
    | contradiction

private theorem middle_branch {i : instruction} {imm : BitVec 13} {rhs lhs : regidx} {op : bop}
    (kind : middleOp i = some (.branch imm rhs lhs op)) : i = .BTYPE (imm, rhs, lhs, op) := by
  unfold middleOp at kind
  split at kind <;> try simp_all only [Option.some.injEq, MiddleOp.branch.injEq, reduceCtorEq]
  split at kind <;> simp_all only [Option.some.injEq, reduceCtorEq]

private theorem middle_jump {i : instruction} {imm : BitVec 21}
    (kind : middleOp i = some (.jump imm)) : i = .JAL (imm, zreg) := by
  unfold middleOp at kind
  split at kind <;> try simp_all only [Option.some.injEq, reduceCtorEq]
  split at kind
  · rename_i index equal
    have dst_eq : index = zreg := by
      cases index with
      | Regidx i =>
        change (i == 0#5) = true at equal
        have zero := beq_iff_eq.mp equal
        rw [zero]
        rfl
    simp_all only [Option.some.injEq, MiddleOp.jump.injEq]
  · contradiction

private theorem keep_counter (s : ScalarState) (dst : regidx) (word : Word)
    (diff : (dst == .Regidx 10) = false) :
    (s.write dst word).read (.Regidx 10) = s.read (.Regidx 10) := by
  simp only [ScalarState.read, ScalarState.write, diff, Bool.false_eq_true, if_false]

theorem middleStep {c : Call} {p : Placement} {initial m : Machine} {site : Site}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (member : site ∈ scalarSites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    (inside : 4 ≤ site.offset ∧ site.offset < 332)
    {s : ScalarState} (view : RegisterView m s) :
    ∃ offset scalar machine, 4 ≤ offset ∧ offset ≤ 332 ∧
      scalarStep site s = some (.offset offset, scalar) ∧
      scalar.read (.Regidx 10) = s.read (.Regidx 10) ∧ machine.mem = m.mem ∧
      RegisterView machine scalar ∧ Stable p initial machine ∧ ImageMapped (p.view machine) c.base ∧
      machine.regs.get? .PC = some (addressAt c.base offset) ∧
      KeepsControl m machine ∧ (observed c site m).data = none ∧
      (∀ writes, (∀ w ∈ writes, PeerSafe c p w.1) →
        ObservedStep c (observed c site m) (applyPeerWrites m writes) (applyPeerWrites machine writes)) := by
  have allowed := middle_localOK member inside
  cases kind : middleOp site.scalar with
  | none => simp [kind] at allowed
  | some op =>
    cases op with
    | arithmetic dst =>
      simp only [kind, Bool.and_eq_true, Bool.not_eq_true', nextOK, decide_eq_true_eq] at allowed
      obtain ⟨word, effect⟩ := middle_arithmetic kind s
      obtain ⟨newStable, newView, newROM, _⟩ := arithmeticFrame view stable rom dst word allowed.1.1
      let next := put (replaceReg (prepared c site m) word dst) .PC (nextAddress c site)
      have newPC : next.regs.get? .PC = some (addressAt c.base (site.offset + site.encoding.width)) :=
        (read_put _ _ _).trans (congrArg some (address_offset _ _ _))
      refine ⟨_, _, next, allowed.2.1, allowed.2.2, effect.scalar, keep_counter s dst word allowed.1.2,
        ?_, newView, newStable, newROM, newPC, KeepsControl.arithmetic c site m dst word, ?_,
        arithmetic_local entry stable member rom pc view effect⟩
      · change (replaceReg (prepared c site m) word dst).mem = _
        cases dst with
        | Regidx index =>
          simp only [replaceReg]
          split <;> rfl
      · cases heq : site.scalar <;> simp_all [middleOp, observed]

    | jump imm =>
      have bounds : 4 ≤ (Int.ofNat site.offset + imm.toInt).toNat ∧
          (Int.ofNat site.offset + imm.toInt).toNat ≤ 332 := by
        simpa only [kind, nextOK, decide_eq_true_eq] using allowed
      have decoded := middle_jump kind
      let offset := (Int.ofNat site.offset + imm.toInt).toNat
      let target := addressAt c.base offset
      let next := put (put (prepared c site m) .nextPC target) .PC target
      refine ⟨offset, s, next, bounds.1, bounds.2, ?_, rfl, rfl,
        ((view.set_next_pc _).set_next_pc _).set_pc _,
        (((stable.prepare site).put .nextPC _ rfl).put .PC _ rfl), rom, read_put _ _ _,
        ((KeepsControl.prepare c site m).trans (KeepsControl.putNext _ _)).trans (KeepsControl.putPC _ _),
        by simp [observed, decoded], jump_local entry stable member rom pc view imm decoded⟩
      simp only [scalarStep, decoded]
      rfl
    | branch imm rhs lhs op =>
      have bounds : (4 ≤ site.offset + site.encoding.width ∧ site.offset + site.encoding.width ≤ 332) ∧
          (4 ≤ (Int.ofNat site.offset + imm.toInt).toNat ∧
            (Int.ofNat site.offset + imm.toInt).toNat ≤ 332) := by
        simpa only [kind, Bool.and_eq_true, nextOK, decide_eq_true_eq] using allowed
      have decoded := middle_branch kind
      have live := branch_local entry stable member rom pc view lhs rhs imm op decoded
      by_cases taken : branchTaken op (s.read lhs) (s.read rhs) = true
      · let offset := (Int.ofNat site.offset + imm.toInt).toNat
        let target := addressAt c.base offset
        let next := put (put (prepared c site m) .nextPC target) .PC target
        refine ⟨offset, s, next, bounds.2.1, bounds.2.2, ?_, rfl, rfl,
          ((view.set_next_pc _).set_next_pc _).set_pc _,
          (((stable.prepare site).put .nextPC _ rfl).put .PC _ rfl), rom, read_put _ _ _,
          ((KeepsControl.prepare c site m).trans (KeepsControl.putNext _ _)).trans (KeepsControl.putPC _ _),
          by simp [observed, decoded], ?_⟩
        · simp only [scalarStep, decoded, if_pos taken, offset]
        · simpa only [if_pos taken] using live
      · let offset := site.offset + site.encoding.width
        let target := addressAt c.base offset
        let next := put (prepared c site m) .PC target
        refine ⟨offset, s, next, bounds.1.1, bounds.1.2, ?_, rfl, rfl,
          (view.set_next_pc _).set_pc _, ((stable.prepare site).put .PC _ rfl), rom, read_put _ _ _,
          (KeepsControl.prepare c site m).trans (KeepsControl.putPC _ _), by simp [observed, decoded], ?_⟩
        · simp only [scalarStep, decoded, if_neg taken, offset]
        · simpa only [if_neg taken] using live

private theorem expected_middle (c : Call) (site : Site) (m : Machine)
    (bound : 4 ≤ site.offset ∧ site.offset < 332) (data : (observed c site m).data = none) :
    observed c site m = expectedAt c site := by
  have a : site.offset ≠ 0 := by omega
  have b : site.offset ≠ 2 := by omega
  have d : site.offset ≠ 336 := by omega
  cases h : observed c site m with
  | mk pc granules traffic =>
    rw [h] at data
    change traffic = none at data
    have pcEq : pc = addressAt c.base site.offset := congrArg TraceEvent.pc h.symm
    have granuleEq := congrArg TraceEvent.granules h.symm
    simp only [expectedAt, if_neg a, if_neg b, if_neg d]
    cases pcEq
    cases granuleEq
    cases data
    rfl

theorem middlePrefix {c : Call} {p : Placement} {initial m : Machine}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (rom : ImageMapped (p.view m) c.base)
    {offset fuel : Nat} (lower : 4 ≤ offset) (upper : offset ≤ 332)
    (pc : m.regs.get? .PC = some (addressAt c.base offset))
    {s t : ScalarState} (view : RegisterView m s) {path : List Nat}
    (run : runUntil 332 fuel offset s = some (path, t)) :
    ∃ next events, Prefix c p m events next ∧ events.map TraceEvent.pc = path.map (addressAt c.base) ∧
      t.read (.Regidx 10) = s.read (.Regidx 10) ∧ next.mem = m.mem ∧
      RegisterView next t ∧ Stable p initial next ∧ ImageMapped (p.view next) c.base ∧
      next.regs.get? .PC = some (addressAt c.base 332) ∧ KeepsControl m next ∧ byteTraffic events = [] ∧
      events = expectedTrace c path := by
  induction fuel generalizing offset m s t path with
  | zero =>
    by_cases stop : offset = 332
    · subst offset
      rw [runUntil_done] at run
      obtain ⟨rfl, rfl⟩ := Option.some.inj run
      exact ⟨m, [], .done m, rfl, rfl, rfl, view, stable, rom, pc, ⟨rfl,rfl⟩, rfl, rfl⟩
    · simp [runUntil, stop] at run
  | succ fuel ih =>
    by_cases stop : offset = 332
    · subst offset
      rw [runUntil_done] at run
      obtain ⟨rfl, rfl⟩ := Option.some.inj run
      exact ⟨m, [], .done m, rfl, rfl, rfl, view, stable, rom, pc, ⟨rfl,rfl⟩, rfl, rfl⟩
    · cases found : siteAt offset with
      | none =>
        simp [runUntil, stop, found] at run
      | some site =>
        have member := List.mem_of_find?_eq_some found
        have agrees := List.find?_some found
        have off : site.offset = offset := beq_iff_eq.mp agrees
        have pc' : m.regs.get? .PC = some (addressAt c.base site.offset) := by rw [off]; exact pc
        have inside : 4 ≤ site.offset ∧ site.offset < 332 := by rw [off]; omega
        obtain ⟨afterOffset, scalar, machine, low, high, step, pointer, memory, agreesView, kept,
          stillMapped, nextPC, control, noData, localStep⟩ := middleStep entry stable member rom pc' inside view
        rw [runUntil_step stop found step] at run
        cases rest : runUntil 332 fuel afterOffset scalar with
        | none => simp only [rest, Option.map_none, reduceCtorEq] at run
        | some remaining =>
          obtain ⟨tailPath, result⟩ := remaining
          rw [rest] at run
          change some (site.offset :: tailPath, result) = some (path, t) at run
          obtain ⟨rfl, rfl⟩ := Option.some.inj run
          obtain ⟨next, events, suffix, length, stillPointer, sameMemory, registerView, frame,
            image, finalPC, controlRest, tailData, tailTrace⟩ := ih kept stillMapped low high nextPC agreesView rest
          refine ⟨next, observed c site m :: events, .next localStep suffix,
            congrArg (List.cons (addressAt c.base site.offset)) length, stillPointer.trans pointer, sameMemory.trans memory,
            registerView, frame, image, finalPC, control.trans controlRest,
            (by rw [byteTraffic, List.filterMap_cons, noData]; exact tailData), ?_⟩
          have h := expected_middle c site m inside noData
          rw [h,tailTrace]
          unfold expectedTrace
          rw [List.filterMap_cons,off,found]
          rfl

end Libp2p.BehaviourPenalty.RISCV64
