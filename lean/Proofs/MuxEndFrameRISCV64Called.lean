import Proofs.MuxEndFrameRISCV64Start
noncomputable section
namespace Libp2p.MuxEndFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

structure Called (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  boundary : StreamKill.RISCV64.Boundary c.inner p t
  mem : t.mem = (pending c p s).mem
  changes : Delta p c.edits (spills c p s) t

theorem dispatch (e : Boundary c p s) (hit : matched c.q) (l : Live c p s t 20)
    (sp : t.regs.get? .x2 = some c.frame) (x : t.regs.get? .x10 = some c.state)
    (y : t.regs.get? .x11 = some c.request) (z : t.regs.get? .x12 = some c.actions) (m : t.mem = (pending c p s).mem)
    (d : Delta p c.edits (spills c p s) t) :
    Recorded c (event c.base 20) t (enterCheck c.base t) ∧ Called c p s (enterCheck c.base t) := by
  obtain ⟨edge,st⟩ := transferCheck e l
  refine ⟨edge.recorded rfl,st,e.childEntry hit _ st (read_put _ _ _) ?_ ?_ ?_ ?_ ?_ m,m,d.same rfl⟩
  · rw [enterCheck,read_put_other _ _ _ _ (by decide),read_put,linkCheck]
  all_goals rw [enterCheck_other _ _ _ (by decide) (by decide) (by decide)] <;> assumption

structure Sent (c : Call) (p : Mapping) (s t : Machine) : Prop where
  stable : Stable p s t
  boundary : StreamRemoteFin.RISCV64.Boundary c.remote p t
  mem : t.mem = (pending c p s).mem
  changes : Delta p c.edits (spills c p s) t

theorem sendFin (e : Boundary c p s) (hit : finish c.q) (l : Live c p s t 18)
    (sp : t.regs.get? .x2 = some c.frame) (x : t.regs.get? .x10 = some (slot c.state c.q))
    (y : t.regs.get? .x11 = some c.actions) (z : t.regs.get? .x12 = some (c.request+160)) (m : t.mem = (pending c p s).mem)
    (d : Delta p c.edits (spills c p s) t) :
    Recorded c (event c.base 18) t (enterFin c.base t) ∧ Sent c p s (enterFin c.base t) := by
  obtain ⟨edge,st⟩ := transferFin e l
  refine ⟨edge.recorded rfl,st,e.finEntry hit _ st (read_put _ _ _) ?_ ?_ ?_ ?_ ?_ m,m,d.same rfl⟩
  · rw [enterFin,read_put_other _ _ _ _ (by decide),read_put,linkFin]
  all_goals rw [enterFin_other _ _ _ (by decide) (by decide) (by decide)] <;> assumption


end Libp2p.MuxEndFrame.RISCV64
