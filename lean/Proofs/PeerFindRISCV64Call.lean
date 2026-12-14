import Requirements.PeerFindRISCV64Call
import Proofs.PeerFindRISCV64Fetch
import Proofs.ByteComparisonRISCV64Equal

noncomputable section

namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Copy.RISCV64 (Event)
open Handle.RISCV64 (Machine)

def compareEntry (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base callIndex s) .nextPC (compareAt base)) .x1 (resume base))
    .PC (compareAt base)

private theorem executeCall (s : Machine) (pc link : BitVec 64) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (nextPC : s.regs.get? .nextPC = some link)
    (aligned : Sail.BitVec.access (pc + offset.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (.Regidx 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + offset.signExtend 64)) .x1 link) := by
  have next : (get_next_pc ()).run s = .ok link s := run_read s .nextPC link nextPC
  have current : (LeanRV64D.readReg .PC).run s = .ok pc s := run_read s .PC pc atPC
  have jump : (jump_to (pc + sign_extend (m := 64) offset)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + offset.signExtend 64)) :=
    permit_jump s (pc + offset.signExtend 64) aligned compressed
  simp only [execute_JAL, run_bind, next, current, jump, run_pure]
  rfl

set_option maxRecDepth 6000 in
theorem branch_to_comparator {mapping : LinuxMapping} {base : Address} {s : Machine}
    (code : FetchContext mapping s base callIndex)
    (even : Sail.BitVec.access (compareAt base) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (prepare base callIndex s) =
      .ok true (prepare base callIndex s)) :
    fetchedStep base callIndex s (compareEntry base s) := by
  have stagedPC : (prepare base callIndex s).regs.get? .PC = some (sitePC base callIndex) :=
    (read_put_other s .nextPC .PC _ (by decide)).trans code.pc
  have destination : sitePC base callIndex + (-22164 : BitVec 21).signExtend 64 = compareAt base :=
    call_target base
  have aligned : Sail.BitVec.access (sitePC base callIndex + (-22164 : BitVec 21).signExtend 64) 0 = 0#1 := by
    rw [destination]
    exact even
  have link : sequential base callIndex = resume base := by
    change base + 100#64 + 4#64 = base + 104#64
    rw [BitVec.add_assoc]
    rfl
  have nextLink : (prepare base callIndex s).regs.get? .nextPC = some (resume base) := by
    unfold prepare
    rw [link]
    exact read_put _ _ _
  have effect := executeCall (prepare base callIndex s) (sitePC base callIndex) (resume base)
    (-22164) stagedPC nextLink aligned compressed
  rw [destination] at effect
  have next : (put (put (prepare base callIndex s) .nextPC (compareAt base)) .x1
      (resume base)).regs.get? .nextPC = some (compareAt base) :=
    (read_put_other _ .x1 .nextPC _ (by decide)).trans (read_put _ _ _)
  exact code.retire effect (compareAt base) next

theorem run_comparator {mapping : LinuxMapping} {base job left right out sp : Address}
    {p : ByteComparison.RISCV64.Placement} {inputs : List Region} {s : Machine}
    (code : FetchContext mapping s base callIndex)
    (even : Sail.BitVec.access (compareAt base) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run (prepare base callIndex s) =
      .ok true (prepare base callIndex s))
    (entry : ByteComparison.RISCV64.Entry p (compareAt base) job left right out sp (resume base)
      inputs (compareEntry base s)) :
    let entering := compareEntry base s
    let events := ByteComparison.RISCV64.publicTrace (compareAt base) job left right out sp
      (ByteComparison.RISCV64.readJob p entering job)
    ∃ returned,
      ComparatorRun base p job left right out sp ((sitePC base callIndex, []) :: events) s returned ∧
      ByteComparison.RISCV64.ABI p sp (resume base) entering returned ∧
      ByteComparison.RISCV64.Result p (compareAt base) job left right out sp (resume base) entering returned := by
  obtain ⟨returned, certified, abi, _, outcome, _, _⟩ :=
    ByteComparison.RISCV64.certifiedInvocation entry
  exact ⟨returned, .linked (branch_to_comparator code even compressed) certified.observed, abi, outcome⟩

#print axioms branch_to_comparator
#print axioms run_comparator

end Libp2p.PeerFind.RISCV64
