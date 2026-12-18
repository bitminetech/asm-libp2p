import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)

variable {m n h : Machine}


theorem stepResolve (e : Boundary c p s)  (l43 : Live c p s t 43) (mem : t.mem = (saved c p s).mem)
    (k2 : t.regs.get? .x2 = some (c.frame))
    (k10 : t.regs.get? .x10 = some (c.state))
    (k11 : t.regs.get? .x11 = some (c.request)) :
    ∃ u, Segment c.base c.caller t (resolvePath c) u ∧ Stable p s u ∧ resolveArgs c p s u := by
  let m43 := t
  have src43 : m43.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k11,BitVec.add_zero] <;> rfl
  have ex43 := Observed.RISCV64.execute_addi (prepared c.base 43 m43) _ (.Regidx 11) (.Regidx 11) 24 _
    (reg11 _ _ ((prepare_read (by decide)).trans src43)) (put11 _ _)
  let m44 := advanceRegister c.base 43 m43 .x11 (c.request+24)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x11 (c.request+24) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have src44 : m44.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k11,BitVec.add_zero] <;> rfl
  have ex44 := Observed.RISCV64.execute_addi (prepared c.base 44 m44) _ (.Regidx 2) (.Regidx 12) 72 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src44)) (put12 _ _)
  let m45 := advanceRegister c.base 44 m44 .x12 (c.frame+72)
  obtain ⟨h44,l45⟩ := l44.writeReg (j:=45) e .x12 (c.frame+72) rfl (by decide) rfl ex44
  have r44 : Recorded c (event c.base 44) m44 m45 := h44.recorded rfl
  let m46 := enterResolve c.base m45
  obtain ⟨h45,stable⟩ := transferResolve e l45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  refine ⟨m46,r43 (r44 (r45 (.done _))),stable,⟨?_,?_,?_,?_,?_⟩,?_,mem⟩
  · exact read_put _ _ _
  · unfold m46 enterResolve
    rw [read_put_other _ _ _ _ (by decide),read_put,linkResolve]
  · simp (disch := decide) only [m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k11,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k11,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k11,BitVec.add_zero] <;> rfl
  · simp (disch := decide) only [m46,m45,m44,m43,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterLookup_other,enterCancel_other,enterResolve_other,enterCreate_other,enterReject_other,enterBind_other,k2,k10,k11,BitVec.add_zero] <;> rfl

end Libp2p.QOpened.RISCV64
