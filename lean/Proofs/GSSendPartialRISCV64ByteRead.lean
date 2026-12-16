import Proofs.GSSendPartialRISCV64Held
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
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


theorem byteRead (e : Boundary c p s) (l : Live c p s t 45) {a : Address} {x : Byte} (hi : c.sourceByte a)
    (val : (p.view t).byteAt a = x)
    (ptr : t.regs.get? .x14 = some a) :
    let n := advanceRegister c.base 45 t .x16 (x.setWidth 64)
    Recorded c (event c.base 45 (some (a,1))) t n ∧ Live c p s n 46 := by
  let m := prepared c.base 45 t
  have ready : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨st, mode, atStatus, mp, user, trans⟩ := e.dataProfile m ready
  have mapped := byte_vmem_from_RAM st mode atStatus mp user trans
    (e.readByte m ready a hi).ordinary
  have src := reg14 m _ ((prepare_read (by decide)).trans ptr)
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero a)
    (e.byteUnmasked m ready a hi) mapped
  change (vmem_read (.Regidx 14) 0 1 (.Load .Data) false false false).run m =
    .ok (.Ok ((p.view t).byteAt a)) m at access
  rw [val] at access
  have ex := IdLess.RISCV64.execute_load_byte m 0 (.Regidx 14) (.Regidx 16) _ _ (put16 m _) access
  obtain ⟨edge,live⟩ := l.writeReg (j := 46) e .x16 (x.setWidth 64) rfl (by decide) rfl ex
  refine ⟨edge.recorded ?_,live⟩
  change event c.base 45 ((t.regs.get? .x14).map (fun x => (x + 0#64,1))) = _
  rw [ptr];simp


end Libp2p.GSSendPartial.RISCV64
