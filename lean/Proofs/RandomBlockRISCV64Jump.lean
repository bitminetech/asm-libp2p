import Proofs.RandomBlockRISCV64Part0
import Proofs.RandomBlockRISCV64Part1
import Proofs.RandomBlockRISCV64Part2

noncomputable section
namespace Libp2p.RandomBlock.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}

theorem progress (e : Entry b d s m) :
    ∃ t n, Progress b d s m t n 21 9 (buffers b d s).pack (item s 7 + 1) := by
  obtain ⟨t2,n2,h2⟩ := beginPack e
  obtain ⟨t3,n3,h3⟩ := pack2 e h2
  obtain ⟨t4,n4,h4⟩ := pack3 e h3
  obtain ⟨t5,n5,h5⟩ := pack4 e h4
  obtain ⟨t6,n6,h6⟩ := pack5 e h5
  obtain ⟨t7,n7,h7⟩ := pack6 e h6
  obtain ⟨t8,n8,h8⟩ := pack7 e h7
  obtain ⟨t9,n9,h9⟩ := pack8 e h8
  obtain ⟨t10,n10,h10⟩ := pack9 e h9
  obtain ⟨t11,n11,h11⟩ := pack10 e h10
  obtain ⟨t12,n12,h12⟩ := pack11 e h11
  obtain ⟨t13,n13,h13⟩ := pack12 e h12
  obtain ⟨t14,n14,h14⟩ := pack13 e h13
  obtain ⟨t15,n15,h15⟩ := pack14 e h14
  obtain ⟨t16,n16,h16⟩ := pack15 e h15
  obtain ⟨t17,n17,h17⟩ := pack16 e h16
  obtain ⟨t18,n18,h18⟩ := pack17 e h17
  obtain ⟨t19,n19,h19⟩ := pack18 e h18
  obtain ⟨t20,n20,h20⟩ := pack19 e h19
  exact pack20 e h20

theorem reach (e : Entry b d s m) :
    ∃ u a, Segment b d (buffers b d s) 0 s m 22 u a ∧ Ready b d s u ∧ preserved s u ∧
      u.mem.read64 ((buffers b d s).pack + 72) = s.reg 1 := by
  obtain ⟨t,n,h⟩ := progress e
  have st := h.changed e (by decide)
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system h.steps.system)
    (h.steps.view e.view) 21 (by decide) h.pc rfl (by intro _ h; cases h)
  have pc : t.pc = b + 58 := h.pc
  have reg (r : Crypto.RISCV64.Reg) : (retire d 21 t).reg r = (t.put 1 (t.pc+4)).reg r := rfl
  have mem : (retire d 21 t).mem = t.mem := rfl
  refine ⟨_,a,.snoc h.steps f,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact congrArg (· + (jumpOffset d).signExtend 64) pc
  · rw [reg]; simpa using h.stack
  · rw [reg]; simpa using h.input
  · rw [reg]; simpa using h.dst
  · rw [reg,reg_put,pc,BitVec.add_assoc]; rfl
  · exact st
  · rw [mem,h.mem,if_pos rfl]; exact store_load _ _ _
  · rw [mem,h.mem,if_pos rfl]; exact commitPacked e.valid (packed_fill _ _ _ _)
  · exact preservePut s t 4 1 (t.pc+4) (by decide) h.kept
  · rw [mem,h.mem,if_pos rfl]
    exact (commitLocal e.valid _ _ 72 (by change 72+8 ≤ 80; decide)).trans <|
      (cell64 (afterFill _ _ _ 72 (by decide) (by decide))).trans (store_load _ _ _)


end Libp2p.RandomBlock.RISCV64
