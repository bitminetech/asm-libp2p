import Proofs.StreamOpenRISCV64Branch
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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

open Sail.ConcurrencyInterfaceV1.PreSail
private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl


theorem literal (s : Machine) (b : Word) (known : s.regs.get? .PC = some (sitePC b 44)) :
    (executeScalar (siteAt 44).scalar).run s =
      .ok (.Retire_Success ()) (put s .x12 (b-65360)) := by
  change (execute_UTYPE 1048560 (.Regidx 12) .AUIPC).run s = _
  have lookup : (get_arch_pc ()).run s = .ok (sitePC b 44) s := run_read s .PC _ known
  simp only [execute_UTYPE, run_bind, lookup, run_pure, RETIRE_SUCCESS]
  change (match (wX_bits (.Regidx 12) (b + 176#64 + (-65536#64))).run s with
    | .ok _ final => EStateM.Result.ok (ExecutionResult.Retire_Success ()) final
    | .error err final => EStateM.Result.error err final) = _
  rw [show b + 176#64 + (-65536#64) = b-65360 by bv_omega]
  rfl

end Libp2p.StreamOpen.RISCV64
