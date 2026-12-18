import Proofs.PeerIdProtoRISCV64Prefix

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}

theorem inlinePath (e : Entry b d s m) (size : (count s).toNat ≤ 42) :
    ∃ u a, Progress b d s m u a 20 7 0 (item s 6) := by
  obtain ⟨t2,n2,h2⟩ := beginPack e
  obtain ⟨t3,n3,h3⟩ := pack2 e h2
  obtain ⟨t4,n4,h4,flag⟩ := pack3 e h3
  obtain ⟨t5,n5,h5⟩ := pack4 e h4 flag size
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
  exact pack19 e h19

theorem progress (e : Entry b d s m) (size : 42 < (count s).toNat) :
    ∃ u a, Long b d s m u a 27 1 (s.reg 10) tag := by
  obtain ⟨t2,n2,h2⟩ := beginPack e
  obtain ⟨t3,n3,h3⟩ := pack2 e h2
  obtain ⟨t4,n4,h4,flag⟩ := pack3 e h3
  obtain ⟨t21,n21,h21⟩ := pack4Long e h4 flag size
  obtain ⟨t22,n22,h22⟩ := pack21 e h21
  obtain ⟨t23,n23,h23⟩ := pack22 e h22
  obtain ⟨t24,n24,h24⟩ := pack23 e h23
  obtain ⟨t25,n25,h25⟩ := pack24 e h24
  obtain ⟨t26,n26,h26⟩ := pack25 e h25
  exact pack26 e h26

theorem reach (e : Entry b d s m) (size : 42 < (count s).toNat) :
    ∃ u a, (∃ start j, Segment b d (buffers b d s) 0 s m 5 start j ∧ Segment b d (buffers b d s) 21 start j 28 u a) ∧ Ready b d s u ∧ preserved s u ∧
      u.mem.read64 (s.reg 11) = tag ∧ u.mem.read64 ((buffers b d s).pack + 8) = s.reg 1 := by
  obtain ⟨t,n,h⟩ := progress e size
  have st := h.stable e (by decide)
  obtain ⟨start,j,first,rest⟩ := h.steps
  obtain ⟨a,f⟩ := fetch_step e (text e st) (e.board.of_system (first.system.trans rest.system))
    (rest.view (first.view e.view)) 27 (by decide) h.pc rfl (by intro _ h; cases h)
  have pc : t.pc = b + 104 := h.pc
  have reg (r : Crypto.RISCV64.Reg) : (retire d 27 t).reg r = (t.put 1 (t.pc+4)).reg r := rfl
  have mem : (retire d 27 t).mem = t.mem := rfl
  refine ⟨_,a,⟨start,j,first,.snoc rest f⟩,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact congrArg (· + (jumpOffset d).signExtend 64) pc
  · rw [reg]; simpa using h.stack
  · rw [reg]; simpa using h.input
  · rw [reg]; simpa [buffers,Layout.key] using h.key
  · rw [reg,reg_put,pc,BitVec.add_assoc]; rfl
  · exact st
  · rw [mem]
    apply st.packed e.valid e.header
  · exact preservePut s t 4 1 (t.pc+4) (by decide) h.kept
  · rw [mem,h.mem,fill,fill]
    simp [buffers,word,store_load]
  · rw [mem,h.mem]
    exact (cell64 (afterFill e.valid _ _ 1 (by decide) 8 (by change 8+8 ≤ 16; decide))).trans (store_load _ _ _)


end Libp2p.PeerIdProto.RISCV64
