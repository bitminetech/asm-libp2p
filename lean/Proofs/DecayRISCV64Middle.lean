import Proofs.DecayRISCV64Public
import Proofs.DecayRISCV64Loads

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset applyPeerWrites)

private inductive MiddleOp
  | arithmetic (dst : regidx)
  | branch (imm : BitVec 13) (rhs lhs : regidx) (op : bop)
  | jump (imm : BitVec 21)

private def middleOp : instruction → Option MiddleOp
  | .RTYPE (_, _, dst, _) | .ITYPE (_, _, dst, _) | .SHIFTIOP (_, _, dst, _)
  | .UTYPE (_, dst, .LUI)
  | .MUL (_, _, dst, ⟨.High, .Unsigned, .Unsigned⟩)
  | .MUL (_, _, dst, ⟨.Low, .Signed, .Signed⟩) => some (.arithmetic dst)
  | .BTYPE (imm, rhs, lhs, op) => some (.branch imm rhs lhs op)
  | .JAL (imm, dst) => if dst == zreg then some (.jump imm) else none
  | _ => none

private def interior (n : Nat) : Prop := 10 ≤ n ∧ n < 546

private def nextOK (n : Nat) : Bool := decide (10 ≤ n ∧ n ≤ 546)

private def middleOK (site : Site) : Bool :=
  if 10 ≤ site.offset ∧ site.offset < 546 then
    match middleOp site.scalar with
    | some (.arithmetic dst) =>
      writableGpr dst && !(dst == .Regidx 10) && nextOK (site.offset + site.encoding.width)
    | some (.branch imm _ _ _) =>
      nextOK (site.offset + site.encoding.width) && nextOK (Int.ofNat site.offset + imm.toInt).toNat
    | some (.jump imm) => nextOK (Int.ofNat site.offset + imm.toInt).toNat
    | none => false
  else true

private theorem middle_linked : sites.all middleOK = true := by decide +kernel

private theorem middle_localOK {site : Site} (member : site ∈ sites) (inside : interior site.offset) :
    (match middleOp site.scalar with
    | some (.arithmetic dst) =>
      writableGpr dst && !(dst == .Regidx 10) && nextOK (site.offset + site.encoding.width)
    | some (.branch imm _ _ _) =>
      nextOK (site.offset + site.encoding.width) && nextOK (Int.ofNat site.offset + imm.toInt).toNat
    | some (.jump imm) => nextOK (Int.ofNat site.offset + imm.toInt).toNat
    | none => false) = true := by
  have bound : 10 ≤ site.offset ∧ site.offset < 546 := inside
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
    | exact ⟨_, .mulhi _ _ _⟩
    | exact ⟨_, .mullo _ _ _⟩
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
    (member : site ∈ sites) (rom : ImageMapped (p.view m) c.base)
    (pc : m.regs.get? .PC = some (addressAt c.base site.offset))
    (inside : 10 ≤ site.offset ∧ site.offset < 546)
    {s : ScalarState} (view : RegisterView m s) :
    ∃ offset scalar machine, 10 ≤ offset ∧ offset ≤ 546 ∧
      scalarStep site s = some (.offset offset, scalar) ∧
      scalar.read (.Regidx 10) = s.read (.Regidx 10) ∧ machine.mem = m.mem ∧ FPControlKept m machine ∧
      RegisterView machine scalar ∧ Stable p initial machine ∧ ImageMapped (p.view machine) c.base ∧
      machine.regs.get? .PC = some (addressAt c.base offset) ∧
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
        ?_, fpControl_arithmetic c site m dst word, newView, newStable, newROM, newPC, arithmetic_local entry stable member rom pc view effect⟩
      change (replaceReg (prepared c site m) word dst).mem = _
      cases dst with
      | Regidx index =>
        simp only [replaceReg]
        split <;> rfl
    | jump imm =>
      have bounds : 10 ≤ (Int.ofNat site.offset + imm.toInt).toNat ∧
          (Int.ofNat site.offset + imm.toInt).toNat ≤ 546 := by
        simpa only [kind, nextOK, decide_eq_true_eq] using allowed
      have decoded := middle_jump kind
      let offset := (Int.ofNat site.offset + imm.toInt).toNat
      let target := addressAt c.base offset
      let next := put (put (prepared c site m) .nextPC target) .PC target
      refine ⟨offset, s, next, bounds.1, bounds.2, ?_, rfl, rfl, ((fpControl_prepare c site m).trans
          (fpControl_put .nextPC _ (by decide) (by decide))).trans
          (fpControl_put .PC _ (by decide) (by decide)),
        ((view.set_next_pc _).set_next_pc _).set_pc _,
        (((stable.prepare site).put .nextPC _ rfl).put .PC _ rfl), rom, read_put _ _ _,
        jump_local entry stable member rom pc view imm decoded⟩
      simp only [scalarStep, decoded]
      rfl
    | branch imm rhs lhs op =>
      have bounds : (10 ≤ site.offset + site.encoding.width ∧ site.offset + site.encoding.width ≤ 546) ∧
          (10 ≤ (Int.ofNat site.offset + imm.toInt).toNat ∧
            (Int.ofNat site.offset + imm.toInt).toNat ≤ 546) := by
        simpa only [kind, Bool.and_eq_true, nextOK, decide_eq_true_eq] using allowed
      have decoded := middle_branch kind
      have live := branch_local entry stable member rom pc view lhs rhs imm op decoded
      by_cases taken : branchTaken op (s.read lhs) (s.read rhs) = true
      · let offset := (Int.ofNat site.offset + imm.toInt).toNat
        let target := addressAt c.base offset
        let next := put (put (prepared c site m) .nextPC target) .PC target
        refine ⟨offset, s, next, bounds.2.1, bounds.2.2, ?_, rfl, rfl, ((fpControl_prepare c site m).trans
            (fpControl_put .nextPC _ (by decide) (by decide))).trans
            (fpControl_put .PC _ (by decide) (by decide)),
          ((view.set_next_pc _).set_next_pc _).set_pc _,
          (((stable.prepare site).put .nextPC _ rfl).put .PC _ rfl), rom, read_put _ _ _, ?_⟩
        · simp only [scalarStep, decoded, if_pos taken, offset]
        · simpa only [if_pos taken] using live
      · let offset := site.offset + site.encoding.width
        let target := addressAt c.base offset
        let next := put (prepared c site m) .PC target
        refine ⟨offset, s, next, bounds.1.1, bounds.1.2, ?_, rfl, rfl, (fpControl_prepare c site m).trans
            (fpControl_put .PC _ (by decide) (by decide)),
          (view.set_next_pc _).set_pc _, ((stable.prepare site).put .PC _ rfl), rom, read_put _ _ _, ?_⟩
        · simp only [scalarStep, decoded, if_neg taken, offset]
        · simpa only [if_neg taken] using live

theorem middlePrefix {c : Call} {p : Placement} {initial m : Machine}
    (entry : Entry c p initial) (stable : Stable p initial m)
    (rom : ImageMapped (p.view m) c.base)
    {offset fuel : Nat} (lower : 10 ≤ offset) (upper : offset ≤ 546)
    (pc : m.regs.get? .PC = some (addressAt c.base offset))
    {s t : ScalarState} (view : RegisterView m s) {path : List Nat}
    (run : runUntil sites 546 fuel offset s = some (path, t)) :
    ∃ next events, Prefix c p m events next ∧ events.length = path.length ∧ events = observations c path ∧
      t.read (.Regidx 10) = s.read (.Regidx 10) ∧ next.mem = m.mem ∧ FPControlKept m next ∧
      RegisterView next t ∧ Stable p initial next ∧ ImageMapped (p.view next) c.base ∧
      next.regs.get? .PC = some (addressAt c.base 546) := by
  induction fuel generalizing offset m s t path with
  | zero =>
    by_cases stop : offset = 546
    · subst offset
      rw [runUntil_done] at run
      obtain ⟨rfl, rfl⟩ := Option.some.inj run
      exact ⟨m, [], .done m, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, view, stable, rom, pc⟩
    · simp only [runUntil.eq_def, if_neg stop, reduceCtorEq] at run
  | succ fuel ih =>
    by_cases stop : offset = 546
    · subst offset
      rw [runUntil_done] at run
      obtain ⟨rfl, rfl⟩ := Option.some.inj run
      exact ⟨m, [], .done m, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, view, stable, rom, pc⟩
    · cases found : sites.find? (fun site => site.offset == offset) with
      | none =>
        rw [runUntil.eq_def, if_neg stop] at run
        simp only [found, bind] at run
        change none = some (path, t) at run
        contradiction
      | some site =>
        have member := List.mem_of_find?_eq_some found
        have agrees := List.find?_some found
        have off : site.offset = offset := beq_iff_eq.mp agrees
        have pc' : m.regs.get? .PC = some (addressAt c.base site.offset) := by rw [off]; exact pc
        have inside : 10 ≤ site.offset ∧ site.offset < 546 := by rw [off]; omega
        obtain ⟨afterOffset, scalar, machine, low, high, step, pointer, memory, fpKept, agreesView, kept,
          stillMapped, nextPC, localStep⟩ := middleStep entry stable member rom pc' inside view
        rw [runUntil_step stop found step] at run
        cases rest : runUntil sites 546 fuel afterOffset scalar with
        | none => simp only [rest, Option.map_none, reduceCtorEq] at run
        | some remaining =>
          obtain ⟨tailPath, result⟩ := remaining
          rw [rest] at run
          change some (site.offset :: tailPath, result) = some (path, t) at run
          obtain ⟨rfl, rfl⟩ := Option.some.inj run
          obtain ⟨next, events, suffix, length, trace, stillPointer, sameMemory, fpSame, registerView, frame,
            image, finalPC⟩ := ih kept stillMapped low high nextPC agreesView rest
          refine ⟨next, observed c site m :: events, .next localStep suffix,
            congrArg Nat.succ length, ?_, stillPointer.trans pointer, sameMemory.trans memory,
            fpKept.trans fpSame, registerView, frame, image, finalPC⟩
          have findSite : sites.find? (fun s => s.offset == site.offset) = some site := by simpa only [off] using found
          rw [middle_observation member inside c m, trace]
          simp only [observations, List.filterMap_cons, findSite, Option.map_some]

end Libp2p.Decay.RISCV64
