import Proofs.DecayRISCV64Scalar

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM

def physicalReg (index : Nat) : {r : Register // RegisterType r = Word} :=
  match index with
  | 1 => ⟨.x1, rfl⟩
  | 2 => ⟨.x2, rfl⟩
  | 3 => ⟨.x3, rfl⟩
  | 4 => ⟨.x4, rfl⟩
  | 5 => ⟨.x5, rfl⟩
  | 6 => ⟨.x6, rfl⟩
  | 7 => ⟨.x7, rfl⟩
  | 8 => ⟨.x8, rfl⟩
  | 9 => ⟨.x9, rfl⟩
  | 10 => ⟨.x10, rfl⟩
  | 11 => ⟨.x11, rfl⟩
  | 12 => ⟨.x12, rfl⟩
  | 13 => ⟨.x13, rfl⟩
  | 14 => ⟨.x14, rfl⟩
  | 15 => ⟨.x15, rfl⟩
  | 16 => ⟨.x16, rfl⟩
  | 17 => ⟨.x17, rfl⟩
  | 18 => ⟨.x18, rfl⟩
  | 19 => ⟨.x19, rfl⟩
  | 20 => ⟨.x20, rfl⟩
  | 21 => ⟨.x21, rfl⟩
  | 22 => ⟨.x22, rfl⟩
  | 23 => ⟨.x23, rfl⟩
  | 24 => ⟨.x24, rfl⟩
  | 25 => ⟨.x25, rfl⟩
  | 26 => ⟨.x26, rfl⟩
  | 27 => ⟨.x27, rfl⟩
  | 28 => ⟨.x28, rfl⟩
  | 29 => ⟨.x29, rfl⟩
  | 30 => ⟨.x30, rfl⟩
  | _ => ⟨.x31, rfl⟩

def projectReg (s : Machine) : regidx → Option Word
  | .Regidx index =>
    if index = 0#5 then some 0 else
      let ref := physicalReg index.toNat
      (s.regs.get? ref.1).map (cast ref.2)

def replaceReg (s : Machine) (value : Word) : regidx → Machine
  | .Regidx index =>
    if index = 0#5 then s else
      let ref := physicalReg index.toNat
      put s ref.1 (cast ref.2.symm value)

private theorem indices (i : BitVec 5) :
    i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 ∨ i = 4#5 ∨ i = 5#5 ∨ i = 6#5 ∨ i = 7#5 ∨ i = 8#5 ∨ i = 9#5 ∨ i = 10#5 ∨
      i = 11#5 ∨ i = 12#5 ∨ i = 13#5 ∨ i = 14#5 ∨ i = 15#5 ∨ i = 16#5 ∨ i = 17#5 ∨ i = 18#5 ∨ i = 19#5 ∨
      i = 20#5 ∨ i = 21#5 ∨ i = 22#5 ∨ i = 23#5 ∨ i = 24#5 ∨ i = 25#5 ∨ i = 26#5 ∨ i = 27#5 ∨ i = 28#5 ∨
      i = 29#5 ∨ i = 30#5 ∨ i = 31#5 := by
  have lim := i.isLt
  have numbers : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨
    i.toNat = 7 ∨ i.toNat = 8 ∨ i.toNat = 9 ∨ i.toNat = 10 ∨ i.toNat = 11 ∨ i.toNat = 12 ∨ i.toNat = 13 ∨
    i.toNat = 14 ∨ i.toNat = 15 ∨ i.toNat = 16 ∨ i.toNat = 17 ∨ i.toNat = 18 ∨ i.toNat = 19 ∨ i.toNat = 20 ∨
    i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨ i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨
    i.toNat = 28 ∨ i.toNat = 29 ∨ i.toNat = 30 ∨ i.toNat = 31 := by omega
  rcases numbers with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h
  all_goals first | (repeat (first | exact Or.inl (BitVec.eq_of_toNat_eq h) | exact BitVec.eq_of_toNat_eq h | right))

theorem read_a_gpr (s : Machine) (r : regidx) (value : Word)
    (stored : projectReg s r = some value) :
    (rX_bits r).run s = .ok value s := by
  cases r with
  | Regidx index =>
    rcases indices index with equal | equal | equal | equal | equal | equal | equal | equal | equal | equal |
      equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal |
      equal | equal | equal | equal | equal | equal | equal | equal | equal
    all_goals subst index
    all_goals
      simp only [projectReg] at stored
      first
      | exact (Option.some.inj stored) ▸ rfl
      | simp [physicalReg] at stored
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ _ _ stored]

theorem write_a_gpr (s : Machine) (r : regidx) (value : Word) :
    (wX_bits r value).run s = .ok () (replaceReg s value r) := by
  cases r with
  | Regidx index =>
    rcases indices index with equal | equal | equal | equal | equal | equal | equal | equal | equal | equal |
      equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal |
      equal | equal | equal | equal | equal | equal | equal | equal | equal
    all_goals subst index
    all_goals rfl

private def registerNumber : Register → Nat
  | .x1 => 1
  | .x2 => 2
  | .x3 => 3
  | .x4 => 4
  | .x5 => 5
  | .x6 => 6
  | .x7 => 7
  | .x8 => 8
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x13 => 13
  | .x14 => 14
  | .x15 => 15
  | .x16 => 16
  | .x17 => 17
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x21 => 21
  | .x22 => 22
  | .x23 => 23
  | .x24 => 24
  | .x25 => 25
  | .x26 => 26
  | .x27 => 27
  | .x28 => 28
  | .x29 => 29
  | .x30 => 30
  | .x31 => 31
  | _ => 0

private theorem physical_index (i : BitVec 5) (nonzero : i ≠ 0#5) :
    registerNumber (physicalReg i.toNat).1 = i.toNat := by
  rcases indices i with equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal |
    equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal | equal |
    equal | equal | equal | equal | equal | equal | equal | equal
  all_goals subst i
  all_goals first | contradiction | rfl

theorem replace_project (s : Machine) (dst src : regidx) (value : Word) :
    projectReg (replaceReg s value dst) src =
      if src == zreg then some 0 else
        if dst == src then some value else projectReg s src := by
  obtain ⟨d⟩ := dst
  obtain ⟨i⟩ := src
  have zeroBeq (a : BitVec 5) : ((.Regidx a : regidx) == zreg) = (a == 0#5) := rfl
  have bothBeq (a b : BitVec 5) :
      ((.Regidx a : regidx) == (.Regidx b : regidx)) = (a == b) := rfl
  by_cases zero : i = 0#5
  · simp [projectReg, zeroBeq, zero]
  · by_cases eq : d = i
    · subst d
      simp only [projectReg, replaceReg, zeroBeq, bothBeq, zero, if_false, beq_self_eq_true, if_true]
      rw [read_put]
      simp
      exact fun h => False.elim (zero h)
    · by_cases zd : d = 0#5
      · subst d
        simp [replaceReg, zeroBeq, bothBeq]
        split
        · rename_i h
          exact False.elim (zero (beq_iff_eq.mp (show (i == 0#5) = true from h)))
        · split
          · rename_i h
            exact False.elim (zero h.symm)
          · rfl
      · have different : (physicalReg i.toNat).1 ≠ (physicalReg d.toNat).1 := by
          intro same
          have nums := (physical_index i zero).symm.trans
            ((congrArg registerNumber same).trans (physical_index d zd))
          exact eq (BitVec.eq_of_toNat_eq nums.symm)
        simp only [projectReg, replaceReg, zeroBeq, bothBeq, zero, zd, if_false]
        rw [read_put_other _ _ _ _ different]
        split
        · rename_i h
          exact False.elim (zero (beq_iff_eq.mp (show (i == 0#5) = true from h)))
        · split
          · rename_i h
            exact False.elim (eq (beq_iff_eq.mp (show ((d : BitVec 5) == (i : BitVec 5)) = true from h)))
          · rfl

def RegisterView (s : Machine) (t : ScalarState) : Prop :=
  ∀ r : regidx, projectReg s r = some (t.read r)

theorem RegisterView.read {s : Machine} {t : ScalarState} (view : RegisterView s t) (r : regidx) :
    (rX_bits r).run s = .ok (t.read r) s :=
  read_a_gpr s r _ (view r)

theorem RegisterView.write {s : Machine} {t : ScalarState} (view : RegisterView s t)
    (r : regidx) (value : Word) : RegisterView (replaceReg s value r) (t.write r value) := by
  intro q
  rw [replace_project]
  simp only [ScalarState.read, ScalarState.write]
  by_cases zero : (q == zreg) = true
  · simp [zero]
  · by_cases eq : (r == q) = true
    · simp [zero, eq]
    · simpa [zero, eq, ScalarState.read] using view q

theorem project_put_non_gpr (s : Machine) (r : Register) (v : RegisterType r)
    (outside : registerNumber r = 0) (target : regidx) :
    projectReg (put s r v) target = projectReg s target := by
  cases target with
  | Regidx index =>
    by_cases zero : index = 0#5
    · simp [projectReg, zero]
    · have other : (physicalReg index.toNat).1 ≠ r := by
        intro eq
        have value := (physical_index index zero).symm.trans
          ((congrArg registerNumber eq).trans outside)
        exact zero (BitVec.eq_of_toNat_eq value)
      simp only [projectReg, zero, if_false]
      rw [read_put_other _ _ _ _ other]

theorem RegisterView.set_pc {s : Machine} {t : ScalarState} (view : RegisterView s t)
    (pc : Word) : RegisterView (put s .PC pc) t := by
  intro r
  rw [project_put_non_gpr s .PC pc rfl]
  exact view r

theorem RegisterView.set_next_pc {s : Machine} {t : ScalarState} (view : RegisterView s t)
    (pc : Word) : RegisterView (put s .nextPC pc) t := by
  intro r
  rw [project_put_non_gpr s .nextPC pc rfl]
  exact view r

theorem read_replace_non_gpr (s : Machine) (dst : regidx) (value : Word) (reg : Register)
    (outside : registerNumber reg = 0) :
    (replaceReg s value dst).regs.get? reg = s.regs.get? reg := by
  cases dst with
  | Regidx index =>
    by_cases zero : index = 0#5
    · simp [replaceReg, zero]
    · have other : reg ≠ (physicalReg index.toNat).1 := by
        intro eq
        have value := (physical_index index zero).symm.trans
          ((congrArg registerNumber eq.symm).trans outside)
        exact zero (BitVec.eq_of_toNat_eq value)
      simp only [replaceReg, zero, if_false]
      exact read_put_other _ _ _ _ other

theorem read_replace_next_pc (s : Machine) (dst : regidx) (value : Word) :
    (replaceReg s value dst).regs.get? .nextPC = s.regs.get? .nextPC :=
  read_replace_non_gpr _ _ _ _ rfl

end Libp2p.Decay.RISCV64
