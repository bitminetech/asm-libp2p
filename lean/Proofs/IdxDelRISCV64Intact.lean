import Proofs.IdxDelRISCV64Loads
import Models.IdxDelRISCV64Schedule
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




structure Intact (c : Call) (p : Mapping) (s : Machine) (i : Nat) (t : Machine) : Prop where
  rows : SameOn p s t c.rows
  unread : ∀ j, i ≤ j → j ≤ c.q.entries.length →
    loadCell p t (cell c.state (pos c.q j)) = loadCell p s (cell c.state (pos c.q j))

theorem Intact.start (c : Call) (p : Mapping) (s : Machine) : Intact c p s 0 s :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Intact.skip {i : Nat} (h : Intact c p s i t) : Intact c p s (i+1) t :=
  ⟨h.rows,fun j hj => h.unread j (by omega)⟩

theorem Intact.transport {i : Nat} (h : Intact c p s i t)
    (eq : u.mem = t.mem) : Intact c p s i u := by
  have m : ∀ a, (p.view u).byteAt a = (p.view t).byteAt a := by
    intro a
    change (u.mem[(p.physical a).toNat]?).getD 0 = (t.mem[(p.physical a).toNat]?).getD 0
    rw [eq]
  refine ⟨fun a ha => (m a).trans (h.rows a ha),?_⟩
  intro j hj bound
  refine Eq.trans ?_ (h.unread j hj bound)
  unfold loadCell
  rw [mapped_equal (v:=p.view u) (w:=p.view t) 4 (fun _ _ => m _)]

theorem Intact.store {i hole : Nat} (h : Intact c p s i t) (e : Boundary c p s)
    (hh : hole < i) (v : Cell) :
    Intact c p s i (storeCell p t (cell c.state (pos c.q hole)) v) := by
  have ok : c.writable (cell c.state (pos c.q hole)) := ⟨_,pos_lt e.valid hole,rfl⟩
  have same : SameOn p t (storeCell p t (cell c.state (pos c.q hole)) v) c.rows :=
    patchAway e ok v c.rows (fun _ hr => .inr (.inr (.inl hr)))
  refine ⟨fun a ha => (same a ha).trans (h.rows a ha),?_⟩
  intro j hj bound
  have bl := e.valid.vacancy
  have ne := positions_distinct e.valid (by omega : hole < j) (by omega)
  refine Eq.trans ?_ (h.unread j hj bound)
  unfold loadCell
  apply congrArg (fun w : BitVec 32 => w.setWidth 32)
  apply mapped_equal
  intro k hk
  let x := address (cell c.state (pos c.q j)) k
  let dst := cell c.state (pos c.q hole)
  change ((MuxRst.RISCV64.patchU32 t (p.physical dst) v).mem[(p.physical x).toNat]?).getD 0 =
    (t.mem[(p.physical x).toNat]?).getD 0
  rw [MuxRst.RISCV64.patchU32_outside]
  intro m hm eq
  have own : c.owned x := wordOwned e ⟨_,pos_lt e.valid j,rfl⟩ _ hk
  exact cell_sep e.layout (pos_lt e.valid _) (pos_lt e.valid _) (Ne.symm ne) hk hm
    (e.injective _ _ own (wordOwned e ok m hm) (eq.trans (e.contiguous _ ok m hm).symm))

theorem readRowKept (e : Boundary c p s) {i : Nat} (st : Intact c p s i t)
    {x : Entry} (hx : x ∈ c.q.target :: c.q.entries) :
    loadWord p t (row c.table c.q x) = loadWord p s (row c.table c.q x) := by
  apply mapped_equal
  intro j hj
  apply st.rows
  have h := (row_fits e.valid hx).1
  simpa only [row,word,BitVec.ofNat_add,BitVec.add_assoc] using
    region_contains_offset c.rows e.layout.2.2.2.2.2 (x.index*c.q.stride+j)
      (by change x.index*c.q.stride+j < recordSize c.q; omega)

theorem readByteKept (e : Boundary c p s) {i : Nat} (st : Intact c p s i t)
    {x : Entry} (hx : x ∈ c.q.target :: c.q.entries) (j : Nat) (hj : j < 32) :
    (p.view t).byteAt (row c.table c.q x+8+word j) = (p.view s).byteAt (row c.table c.q x+8+word j) := by
  apply st.rows
  have h := (row_fits e.valid hx).1
  simpa only [row,word,BitVec.ofNat_add,BitVec.add_assoc] using
    region_contains_offset c.rows e.layout.2.2.2.2.2 (x.index*c.q.stride + 8 + j)
      (by change x.index*c.q.stride + 8 + j < recordSize c.q; omega)

end Libp2p.IdxDel.RISCV64
