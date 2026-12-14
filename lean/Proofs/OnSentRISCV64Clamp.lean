import Proofs.OnSentRISCV64Values

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

def smaller (c : Call) (p : Mapping) (s : Machine) : Prop :=
  (c.count p s).toNat < (c.old p s).toNat

instance (c : Call) (p : Mapping) (s : Machine) : Decidable (smaller c p s) :=
  inferInstanceAs (Decidable ((c.count p s).toNat < (c.old p s).toNat))

def pick (c : Call) (p : Mapping) (s : Machine) :=
  if smaller c p s then c.count p s else c.old p s

def clampPath (c : Call) (p : Mapping) (s : Machine) : List (Fin 24) :=
  [14] ++ (if smaller c p s then [] else [15])

theorem clamp (e : Entry c p s) (a : AtSite c p s t 14) (saved : Saved c p s t)
    (ptr : t.regs.get? .x7 = some (c.stateWord (c.offset p s)))
    (old : t.regs.get? .x5 = some (c.old p s)) (count : t.regs.get? .x6 = some (c.count p s)) :
    ∃ v, ClosedPath c p (path c p s (clampPath c p s)) t v ∧ AtSite c p s v 16 ∧ Saved c p s v ∧
      v.regs.get? .x7 = some (c.stateWord (c.offset p s)) ∧
      v.regs.get? .x5 = some (c.old p s) ∧ v.regs.get? .x6 = some (pick c p s) := by
  obtain ⟨m, branch⟩ := checkAmount e a _ _ old count
  change Flow c p s t m 14 (if smaller c p s then 16 else 15) at branch
  have save := saved.flow branch
  have addr := (branch.regs .x7 (by decide) (by decide)).trans ptr
  have prior := (branch.regs .x5 (by decide) (by decide)).trans old
  by_cases small : smaller c p s
  · rw [if_pos small] at branch
    rw [clampPath, if_pos small, pick, if_pos small]
    exact ⟨m, register_chain branch.edge (.done _), branch.active, save, addr, prior,
      (branch.regs .x6 (by decide) (by decide)).trans count⟩
  · rw [if_neg small] at branch
    rw [clampPath, if_neg small, pick, if_neg small]
    let v := advanceRegister c.base 15 m .x6 (c.old p s)
    have mv : ClosedStep c p s 15 m v := by
      refine ClosedStep.writeRegister e branch.active.stable branch.active.loaded 15 branch.active.pc
        .x6 _ (by decide) rfl ?_
      intro z regs
      change (execute_RTYPE (.Regidx 5) (.Regidx 0) (.Regidx 6) .ADD).run z = _
      refine ShellSize.RISCV64.execute_add z _ _ _ 0#64 _ _ rfl
        (read5 z _ (read_prepared regs (by decide) prior)) ?_
      rw [BitVec.zero_add]
      rfl
    exact ⟨v, register_chain branch.edge (register_chain mv (.done _)), branch.active.register _ _ rfl rfl,
      save.register _ (by decide), (unchanged _ (by decide) (by decide) (by decide)).trans addr,
      (unchanged _ (by decide) (by decide) (by decide)).trans prior, updated _ (by decide)⟩

theorem subtractStep (e : Entry c p s) (a : AtSite c p s t 16)
    (old : t.regs.get? .x5 = some (c.old p s)) (count : t.regs.get? .x6 = some (pick c p s)) :
    ClosedStep c p s 16 t (advanceRegister c.base 16 t .x5 (subtract (c.old p s) (c.count p s))) := by
  refine ClosedStep.writeRegister e a.stable a.loaded 16 a.pc .x5 _ (by decide) rfl ?_
  intro m regs
  change (execute_RTYPE (.Regidx 6) (.Regidx 5) (.Regidx 5) .SUB).run m = _
  have x := read5 m _ (read_prepared regs (by decide) old)
  have y := read6 m _ (read_prepared regs (by decide) count)
  have z : subtract (c.old p s) (c.count p s) = c.old p s - pick c p s :=
    subtract_eq_clamp _ _
  rw [z]
  simp only [execute_RTYPE, run_bind, run_pure, x, y, RETIRE_SUCCESS]
  rfl

end Libp2p.OnSent.RISCV64
