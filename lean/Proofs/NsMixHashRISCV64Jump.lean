import Proofs.NsMixHashRISCV64Part0

noncomputable section
namespace Libp2p.NsMixHash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}

theorem progress (e : Entry b d s m) :
    ∃ t n, Progress b d s m t n 10 4 (s.reg 10) (item s 3) := by
  obtain ⟨t2,n2,h2⟩ := beginPack e
  obtain ⟨t3,n3,h3⟩ := pack2 e h2
  obtain ⟨t4,n4,h4⟩ := pack3 e h3
  obtain ⟨t5,n5,h5⟩ := pack4 e h4
  obtain ⟨t6,n6,h6⟩ := pack5 e h5
  obtain ⟨t7,n7,h7⟩ := pack6 e h6
  obtain ⟨t8,n8,h8⟩ := pack7 e h7
  obtain ⟨t9,n9,h9⟩ := pack8 e h8
  exact pack9 e h9

theorem reach (e : Entry b d s m) :
    ∃ u a, Segment b d (buffers b d s) 0 s m 11 u a ∧ Ready b d s u ∧ preserved s u ∧
      u.mem.read64 ((buffers b d s).pack + 8) = s.reg 1 := by
  obtain ⟨t,n,h⟩ := progress e
  have st := h.stable e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 10 (by decide) h.pc rfl (by intro _ h; cases h)
  have pc : t.pc = b + 36 := h.pc
  have reg (r : Crypto.RISCV64.Reg) : (retire d 10 t).reg r = (t.put 1 (t.pc+4)).reg r := rfl
  have mem : (retire d 10 t).mem = t.mem := rfl
  refine ⟨_,a,.snoc h.steps f,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact congrArg (· + (jumpOffset d).signExtend 64) pc
  · rw [reg]; simpa using h.stack
  · rw [reg]; simpa using h.input
  · rw [reg]; simpa using h.key
  · rw [reg,reg_put,pc,BitVec.add_assoc]; rfl
  · exact st
  · rw [mem]
    apply st.packed e.valid e.header
    rw [h.mem]; exact lanes _ _ _ _
  · exact preservePut s t 4 1 (t.pc+4) (by decide) h.kept
  · rw [mem,h.mem]
    exact (cell64 (afterFill e.valid _ _ 8 (by change 8+8 ≤ 16; decide))).trans (store_load _ _ _)


end Libp2p.NsMixHash.RISCV64
