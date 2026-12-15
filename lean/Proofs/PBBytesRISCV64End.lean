import Proofs.PBBytesRISCV64Frame
noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)
theorem runfinishTrace (e : Boundary c p s) {a d : Word}
    (h : Held c p s t 27 a d 0) (dist : d - c.dst = word c.q.total) :
    ∃ u, Segment c.base c.caller t (finishTrace c) u ∧
      Final c p s u 0 (storeWord p t c.output (word c.q.total)) ∧ Delta p c.owned s u := by
  let t27 := t
  have l27 := h.live
  have ex27 := branch27 e l27 h.val
  dsimp only at ex27
  erw [if_pos rfl] at ex27
  let t34 := redirect c.base 27 34 t27
  obtain ⟨h27,l34⟩ := l27.taken (j:=34) e ex27
  have edge27 : Recorded c (event c.base 27) t27 t34 := h27.recorded rfl
  have at34_14 : t34.regs.get? .x14 = some (d) := by
    simp (disch := decide) only [t34,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.cur
  have at34_12 : t34.regs.get? .x12 = some (c.dst) := by
    simp (disch := decide) only [t34,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.dest
  have ex34 := Observed.RISCV64.execute_sub (prepared c.base 34 t34) _ (.Regidx 12) (.Regidx 14) (.Regidx 14)
    (d) (c.dst) (reg14 _ _ ((prepare_read (by decide)).trans at34_14)) (reg12 _ _ ((prepare_read (by decide)).trans at34_12)) (put14 _ _)
  let t35 := advanceRegister c.base 34 t34 .x14 (d - c.dst)
  obtain ⟨h34,l35⟩ := l34.writeReg (j:=35) e .x14 (d - c.dst) rfl (by decide) rfl ex34
  have edge34 : Recorded c (event c.base 34) t34 t35 := h34.recorded rfl
  have at35_14 : t35.regs.get? .x14 = some (d - c.dst) := advance_known _ _ _ _ _ (by decide)
  have at35_13 : t35.regs.get? .x13 = some (c.output) := by
    simp (disch := decide) only [t35,t34,advance_other,proceeded,redirected,stored_other,store_other]
    exact h.output
  let t36 := storeAdvanced p c.base 35 t35 c.output (word c.q.total)
  have number : t35.regs.get? .x14 = some (word c.q.total) := by rw [← dist];exact at35_14
  obtain ⟨h35,l36⟩ := l35.store (j:=36) (ptr:=c.output) (a:=c.output) (word:=word c.q.total)
    e (.Regidx 14) (.Regidx 13) 0 rfl rfl e.outputAligned (BitVec.add_zero _)
    (reg13 _ _ ((prepare_read (by decide)).trans at35_13)) (reg14 _ _ ((prepare_read (by decide)).trans number)) rfl
  have edge35 : Recorded c (event c.base 35 (some (c.output,8))) t35 t36 := by
    apply h35.recorded
    change event c.base 35 ((t35.regs.get? .x13).map (fun x => (x + 0#64,8))) = _
    rw [at35_13]; simp
  obtain ⟨u,tail,final⟩ := success e (m:=storeWord p t c.output (word c.q.total)) l36 rfl
  exact ⟨u,edge27 (edge34 (edge35 (tail))),final,
    (Delta.word e h.delta (a:=c.output) rfl (wordOwned e rfl) (word c.q.total)).same final.2.2.2⟩


end Libp2p.PBBytes.RISCV64
