import Models.PeerIdProtoRISCV64Trace

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

theorem jal (m : Machine) (s : CPU) (h : StateAgrees m s) (board : ScalarBoard m)
    (d : Relocation) (aligned : (s.pc + (jumpOffset d).signExtend 64).toNat % 2 = 0) :
    RetiresTo m 4 (.JAL (jumpOffset d,.Regidx 1)) (retire d 27 s) := by
  let link := (s.advance 4).pc
  let dst := s.pc + (jumpOffset d).signExtend 64
  let next := setNextPC m link
  let written := writeGpr (setNextPC next dst) 1 link
  have hn : RegistersAgree next s := h.regs.next _
  have he := run_JAL next s hn 1 (jumpOffset d) link _ (lookup_setNextPC m link)
    (halfwordAddress _ aligned) (board.of_system (SystemRegistersAgree.setNextPC m link)).misa
    (by decide)
  refine ⟨setPC written dst, ?_, ⟨((hn.next dst).put 1 link).setPC dst,?_⟩, ?_⟩
  · apply run_retireScalar m written s h.regs 4 (.JAL (jumpOffset d,.Regidx 1)) dst he
    exact (lookup_writeGpr_nextPC _ _ _).trans (lookup_setNextPC next dst)
  · exact h.ram.of_mem_eq rfl
  · exact (((SystemRegistersAgree.setNextPC m link).trans (SystemRegistersAgree.setNextPC next dst)).trans
      (SystemRegistersAgree.writeGpr _ 1 link)).trans (SystemRegistersAgree.setPC written dst)

end Libp2p.PeerIdProto.RISCV64
