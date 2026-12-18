import Proofs.OnOpenStreamRISCV64Write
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

theorem reservation (e : Boundary c p s) (m : Machine) :
    Delta p c.actionMem.Contains (notice c p m) (reserved c p m) := by
  unfold reserved ActionReserve.RISCV64.expected ActionReserve.appendRecord ShellEvent.appendRecord
  by_cases fit : Fits (action c.q)
  · rw [if_pos fit]
    have d := Delta.set e (Delta.refl p c.actionMem.Contains (notice c p m))
      (actionHeader e 16 (by decide) (by decide)) (fun _ a => actionPart e (i:=16)
        (actionBound e) a) (word (ShellEvent.newCount (action c.q)))
    have d := Delta.set e d (actionStart e fit) (fun _ a => firstPayload e fit a) 32
    have d := Delta.set e d (actionWrite e fit 8 (by decide) (by decide)) (fun _ a => payload e fit 8 (by decide) a) 12
    have d := Delta.set e d (actionWrite e fit 16 (by decide) (by decide)) (fun _ a => payload e fit 16 (by decide) a) 0
    exact Delta.set e d (actionWrite e fit 24 (by decide) (by decide)) (fun _ a => payload e fit 24 (by decide) a) 0
  · rw [if_neg fit]
    exact Delta.refl _ _ _


end Libp2p.OnOpenStream.RISCV64
