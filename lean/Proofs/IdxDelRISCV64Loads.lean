import Proofs.IdxDelRISCV64Branch
import Proofs.IdxDelBounds
noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




open IdxFind.RISCV64 (reg30 put30)

theorem Live.readCell (e : Boundary c p s) (l : Live c p s t 43) {a : Address}
    (ok : c.readable a 4) (ptr : t.regs.get? .x7 = some a) :
    let v := (loadCell p t a).setWidth 64
    let n := advanceRegister c.base 43 t .x5 v
    Edge c 43 t n ∧ Live c p s n 44 := by
  apply l.writeReg e .x5 _ rfl (by decide) rfl
  let m := prepared c.base 43 t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,translation⟩ := e.dataProfile _ prep
  have src := reg7 m _ ((prepare_read (by decide)).trans ptr)
  have read := IdxFind.RISCV64.cell_vmem_from_RAM (.Regidx 7) status mode ms mprv user translation
    (e.read _ prep a 4 ok).ordinary ok.1 src (BitVec.add_zero a) (e.readUnmasked _ prep a 4 ok)
  exact ListOutbound.RISCV64.execute_load32 m (.Regidx 7) (.Regidx 5) _ _ (put5 m _) read

theorem Live.readByte (e : Boundary c p s) (l : Live c p s t 21) {a : Address}
    (ok : c.readable a 1) (ptr : t.regs.get? .x6 = some a) :
    let v := ((p.view t).byteAt a).setWidth 64
    let n := advanceRegister c.base 21 t .x30 v
    Edge c 21 t n ∧ Live c p s n 22 := by
  apply l.writeReg e .x30 _ rfl (by decide) rfl
  let m := prepared c.base 21 t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,translation⟩ := e.dataProfile _ prep
  have src := reg6 m _ ((prepare_read (by decide)).trans ptr)
  have mapped := byte_vmem_from_RAM status mode ms mprv user translation (e.read _ prep a 1 ok).ordinary
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero a)
    (e.readUnmasked _ prep a 1 ok) mapped
  exact IdLess.RISCV64.execute_load_byte m 0 (.Regidx 6) (.Regidx 30) _ _ (put30 m _) access

theorem readSlot (e : Boundary c p s) {i : Nat} (hi : i < c.q.slots) :
    c.readable (cell c.state i) 4 :=
  ⟨cell_aligned e.layout hi,.inr (.inl ⟨wordOwned e ⟨i,hi,rfl⟩,rfl⟩)⟩

theorem readHeader (e : Boundary c p s) {i : Nat} (hi : i < 3) :
    c.readable (c.key+word (i*8)) 8 := by
  refine ⟨header_aligned e.layout hi,.inl ⟨?_,rfl⟩⟩
  intro j hj
  rw [word,address_offset]
  exact region_contains_offset c.arg e.layout.2.2.2.2.1 (i*8+j) (by change i*8+j < 24; omega)

theorem readRow (e : Boundary c p s) {x : Entry} (hx : x ∈ c.q.target :: c.q.entries) :
    c.readable (row c.table c.q x) 8 := by
  refine ⟨row_aligned e.valid e.layout hx,.inr (.inr ⟨?_,.inr rfl⟩)⟩
  intro j hj
  rw [row,word,address_offset]
  have h := (row_fits e.valid hx).1
  exact region_contains_offset c.rows e.layout.2.2.2.2.2 (x.index*c.q.stride+j) (by change x.index*c.q.stride+j < recordSize c.q; omega)

theorem readID (e : Boundary c p s) {x : Entry} (hx : x ∈ c.q.target :: c.q.entries)
    (i : Nat) (hi : i < 32) : c.readable (row c.table c.q x+8+word i) 1 := by
  refine ⟨Nat.mod_one _,.inr (.inr ⟨?_,.inl rfl⟩)⟩
  intro j hj
  have h := (row_fits e.valid hx).1
  simpa only [row,word,BitVec.ofNat_add,BitVec.add_assoc] using
    region_contains_offset c.rows e.layout.2.2.2.2.2 (x.index*c.q.stride + 8 + i + j)
      (by change x.index*c.q.stride + 8 + i + j < recordSize c.q; omega)

end Libp2p.IdxDel.RISCV64
