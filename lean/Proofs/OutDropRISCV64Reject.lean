import Proofs.OutDropRISCV64Head

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

theorem invalidHead (e : Entry c p s) (bad : ¬ accepts c.length c.count) :
    ∃ t, ClosedPath c p (if capacity < c.length then path c [0,1,2,3] else path c [0,1,2,3,4]) s t ∧
      Head c p s t 28 := by
  obtain ⟨a, first, h⟩ := loads e
  obtain ⟨d, check⟩ := checkLength e h.site h.capacity h.length
  by_cases large : capacity < c.length
  · rw [if_pos large] at check ⊢
    exact ⟨d, first.concat (register_chain check.edge (.done _)), h.flow check⟩
  · rw [if_neg large] at check ⊢
    have ready := h.flow check
    obtain ⟨v, take⟩ := checkCount e ready.site ready.length ready.count
    have over : c.length < c.count := Nat.lt_of_not_ge (fun ok => bad ⟨ok,Nat.le_of_not_gt large⟩)
    rw [if_pos over] at take
    exact ⟨v, first.concat (register_chain check.edge (register_chain take.edge (.done _))), ready.flow take⟩

theorem sameView (p : Placement) (eq : t.mem = s.mem) : p.view t = p.view s := by
  simp only [Discv5.RISCV64.LinuxRAM.Placement.view, eq]

theorem reject (e : Entry c p s) (bad : ¬ accepts c.length c.count) :
    ∃ v, ClosedPath c p c.prefix s v ∧ ABI c p s v ∧ Result c p s v ∧ v.mem = s.mem := by
  obtain ⟨a, first, h⟩ := invalidHead e bad
  let d := advanceRegister c.base 28 a .x10 1#64
  let v := exit c.base 29 d c.returnPC
  have answer : ClosedStep c p 28 a d := by
    refine ClosedStep.writeRegister e h.site.stable h.site.loaded 28 h.site.pc .x10 _ (by decide) rfl ?_
    intro m _
    exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 1 0#64 rfl rfl
  have here : AtSite c p s d 29 := h.site.register _ _ rfl rfl
  have link : d.regs.get? .x1 = some c.returnPC :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans h.link
  have stack : d.regs.get? .x2 = some c.stack :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans h.stack
  have rc : d.regs.get? .x10 = some 1#64 := advancedReg _ (by decide)
  have last : ClosedStep c p 29 d v := exitEdge e here (.inr rfl) link
  have path' : ClosedPath c p (path c [28,29]) a v :=
    register_chain answer (register_chain last (.done _))
  have stable : Stable p s v :=
    ((here.stable.put .nextPC _ rfl).put .nextPC c.returnPC rfl).put .PC c.returnPC rfl
  have mem : v.mem = s.mem := h.mem
  refine ⟨v, ?_, ⟨read_put _ _ _, ?_, ?_, stable⟩, ?_, mem⟩
  · by_cases large : capacity < c.length
    · rw [if_pos large] at first
      simp only [Call.prefix, if_pos large]
      exact first.concat path'
    · have over : c.length < c.count := Nat.lt_of_not_ge (fun ok => bad ⟨ok,Nat.le_of_not_gt large⟩)
      rw [if_neg large] at first
      simp only [Call.prefix, if_neg large, if_pos over]
      exact first.concat path'
  · simpa (disch := decide) only [v, exit, prepare, read_put_other] using link
  · simpa (disch := decide) only [v, exit, prepare, read_put_other] using stack
  · obtain ⟨statusBad, lengthSame, keep⟩ := rejected (before := bytes c p s) bad
    unfold Result
    rw [statusBad, lengthSame, keep, sameView p mem, e.lengthMemory]
    refine ⟨?_, by simp only [Call.length, BitVec.ofNat_toNat, BitVec.setWidth_eq], ?_⟩
    · simpa (disch := decide) only [v, exit, prepare, read_put_other] using rc
    · intro i _
      unfold bytes
      rw [sameView p mem]

end Libp2p.OutDrop.RISCV64
