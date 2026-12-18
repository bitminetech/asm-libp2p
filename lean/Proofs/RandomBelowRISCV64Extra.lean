import Models.RandomBelowRISCV64Trace

noncomputable section
namespace Libp2p.RandomBelow.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

theorem compare_step (m : Machine) (s : CPU) (view : StateAgrees m s) (d : Relocation) :
    RetiresTo m 4 (site d 14).instr (retire d 14 s) := by
  let next := setNextPC m (s.advance 4).pc
  obtain ⟨out,h,r,a,sys⟩ := retireGpr m s view.regs 4
    (.RTYPE (.Regidx 6, .Regidx 7, .Regidx 29, .SLTU)) 29
    (if (s.reg 7).toNat < (s.reg 6).toNat then 1 else 0)
    (run_RTYPE next s (view.regs.next _) 29 7 6 .SLTU)
  exact ⟨out,h,⟨r,view.ram.of_mem_eq a⟩,sys⟩

theorem subtract_step (m : Machine) (s : CPU) (view : StateAgrees m s) (d : Relocation) :
    RetiresTo m 4 (site d 17).instr (retire d 17 s) := by
  let next := setNextPC m (s.advance 4).pc
  obtain ⟨out,h,r,a,sys⟩ := retireGpr m s view.regs 4
    (.RTYPE (.Regidx 29, .Regidx 7, .Regidx 7, .SUB)) 7
    (s.reg 7 - s.reg 29) (run_RTYPE next s (view.regs.next _) 7 7 29 .SUB)
  exact ⟨out,h,⟨r,view.ram.of_mem_eq a⟩,sys⟩

end Libp2p.RandomBelow.RISCV64
