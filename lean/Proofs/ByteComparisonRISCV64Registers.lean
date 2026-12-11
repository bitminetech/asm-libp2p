import Proofs.ByteComparisonRISCV64Boundary

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR)

theorem readStaged (r : GPR) {base : Address} {i : Index} {s : Machine} {v : Address}
    (known : r.get s = some v) : (rX_bits (.Regidx r.index)).run (staged base i s) =
      .ok v (staged base i s) :=
  r.read ((r.getNext s _).trans known)

theorem readSP {s : Machine} {sp : Address} (known : s.regs.get? .x2 = some sp) :
    (rX_bits (.Regidx 2)).run s = .ok sp s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 sp known]

theorem readRA {s : Machine} {ra : Address} (known : s.regs.get? .x1 = some ra) :
    (rX_bits (.Regidx 1)).run s = .ok ra s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x1 ra known]

theorem writeSP (s : Machine) (sp : Address) :
    (wX_bits (.Regidx 2) sp).run s = .ok () (put s .x2 sp) := rfl

theorem writeRA (s : Machine) (ra : Address) :
    (wX_bits (.Regidx 1) ra).run s = .ok () (put s .x1 ra) := rfl

def stackStep (base : Address) (i : Index) (s : Machine) (value : Address) : Machine :=
  put (put (staged base i s) .x2 value) .PC (sequentialTarget base i)

theorem stackAdjust {mapping : LinuxMapping} {base sp : Address} {s : Machine} {i : Index}
    {op : Address → Address} (code : CodeAt mapping base i s)
    (which : Immediate i (.Regidx 2) (.Regidx 2) op) (known : s.regs.get? .x2 = some sp) :
    Fetched base i s (stackStep base i s (op sp)) := by
  have stagedSP : (staged base i s).regs.get? .x2 = some sp :=
    (read_put_other s .nextPC .x2 _ (by decide)).trans known
  exact code.immediate which (readSP stagedSP) (writeSP _ _)
    ((read_put_other _ .x2 .nextPC _ (by decide)).trans (read_put _ _ _))

theorem Frame.stackStep {p : Placement} {writes : List Discv5.Baseline.Region} {s t : Machine}
    (frame : Frame p writes s t) (base : Address) (i : Index) (value : Address) :
    Frame p writes s (stackStep base i t value) :=
  (((frame.stage base i).trans (Frame.putLocal p writes _ .x2 rfl value)).trans
    (Frame.putLocal p writes _ .PC rfl _))

theorem stackStep_stack (base : Address) (i : Index) (s : Machine) (value : Address) :
    (stackStep base i s value).regs.get? .x2 = some value :=
  (read_put_other _ .PC .x2 _ (by decide)).trans (read_put _ _ _)

theorem stackStep_pc (base : Address) (i : Index) (s : Machine) (value : Address) :
    (stackStep base i s value).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem stackStep_link (base : Address) (i : Index) (s : Machine) (value : Address) :
    (stackStep base i s value).regs.get? .x1 = s.regs.get? .x1 :=
  (read_put_other _ .PC .x1 _ (by decide)).trans
    ((read_put_other _ .x2 .x1 _ (by decide)).trans (read_put_other _ .nextPC .x1 _ (by decide)))

end Libp2p.ByteComparison.RISCV64
