import Proofs.StreamAbortRISCV64Start
noncomputable section
namespace Libp2p.StreamAbort.RISCV64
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
  boundary : StreamReset.RISCV64.Boundary c.inner p t
  mem : t.mem = (pending c p s).mem
  changes : Delta p c.edits (spills c p s) t

theorem actionWrite (e : Boundary c p s) {a : Address} (ok : (¬room c.q < 24 ∧
    (a = c.actions+16 ∨ a = c.dest ∨ a = c.dest+8 ∨ a = c.dest+16)) ∨
    (¬room c.q < 32 ∧ a = c.dest+24)) (d : Delta p c.edits (spills c p s) t) (v : Word) :
    Delta p c.edits (spills c p s) (storeWord p t a v) :=
  Delta.word e d (.inr ok) (fun i hi => .inl (actionPart e ok i hi)) v

theorem dispatch (e : Boundary c p s) (l : Live c p s t 37)
    (sp : t.regs.get? .x2 = some c.frame) (x : t.regs.get? .x10 = some c.state)
    (y : t.regs.get? .x11 = some c.request) (m : t.mem = (pending c p s).mem)
    (d : Delta p c.edits (spills c p s) t) :
    Recorded c (event c.base 37) t (enterCheck c.base t) ∧ Called c p s (enterCheck c.base t) := by
  obtain ⟨edge,st⟩ := transferCheck e l
  refine ⟨edge.recorded rfl,st,e.resetEntry _ st (read_put _ _ _) ?_ ?_ ?_ ?_ m,m,d.same rfl⟩
  · rw [enterCheck,read_put_other _ _ _ _ (by decide),read_put,linkCheck]
  all_goals rw [enterCheck_other _ _ _ (by decide) (by decide) (by decide)] <;> assumption

end Libp2p.StreamAbort.RISCV64
