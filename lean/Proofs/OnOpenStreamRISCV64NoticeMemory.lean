import Proofs.ActionReserveRISCV64Equal
import Proofs.OnOpenStreamRISCV64AllocateCall
import Proofs.OnOpenStreamRISCV64Action
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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


variable {h m : Machine}
open ShellEvent (Fits dest)

theorem noticeReason (e : Boundary c p s) {why : Word} (reason : loadWord p m (c.frame+40) = why) :
    loadWord p (notice c p m) (c.frame+40) = why := by
  have p0 := reason
  have p1 := (apartWord e m 40 72 (by decide) (by decide) (by decide) (by decide) (32)).trans p0
  have p2 := (apartWord e (storeWord p m (c.frame+72) (32)) 40 80 (by decide) (by decide) (by decide) (by decide) (12)).trans p1
  exact p2


theorem sameFill (p : Mapping) (a : Word) (n i : Nat) (eq : t.mem = m.mem) :
    (ShellEvent.fill (storeWord p) a i t n).mem = (ShellEvent.fill (storeWord p) a i m n).mem := by
  induction n generalizing i t m with
  | zero => exact eq
  | succ n ih => exact ih (i+1) (storeEq eq (a+ShellEvent.displacement i) 0 p)

theorem sameReserve (p : Mapping) (a : Word) (q : ActionReserve.Request) (eq : t.mem = m.mem) :
    (ActionReserve.RISCV64.expected p t a q).mem = (ActionReserve.RISCV64.expected p m a q).mem := by
  unfold ActionReserve.RISCV64.expected ActionReserve.appendRecord ShellEvent.appendRecord
  by_cases fit : Fits q
  · simp only [if_pos fit]
    have d := storeEq eq (a+16) (word (ShellEvent.newCount q)) p
    have d := storeEq d (dest a q) (ShellEvent.record q 0) p
    have d := storeEq d (dest a q + 8) (ShellEvent.record q 1) p
    exact sameFill p (dest a q) q.words 0 d
  · simp only [if_neg fit]
    exact eq

end Libp2p.OnOpenStream.RISCV64
