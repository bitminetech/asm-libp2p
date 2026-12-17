import Proofs.KeepOutboundRISCV64CellState
import Proofs.SortScoreAddresses
import Proofs.SortScoreRISCV64Control
noncomputable section
namespace Libp2p.SortScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 66} {xs : List Peer} {k l : Nat} {v : Peer}
open MuxRst.RISCV64 (patchU32 patchU32_outside)

def Delta (p : Mapping) (P : Address → Prop) (s t : Machine) :=
  ∀ a : Address, (∀ x, P x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

variable {P Q : Address → Prop}
theorem Delta.refl (p : Mapping) (P : Address → Prop) (s : Machine) : Delta p P s s := fun _ _ => rfl

theorem Delta.view (d : Delta p P s t) {a : Address} (away : ∀ x, P x → p.physical a ≠ p.physical x) :
    (p.view t).byteAt a = (p.view s).byteAt a := congrArg (fun x : Option (BitVec 8) => x.getD 0) (d _ away)

theorem Delta.same (d : Delta p P s t) (eq : u.mem = t.mem) : Delta p P s u := by
  intro x hx; rw [eq];exact d _ hx

theorem Delta.outside (e : Boundary c p s) {m : Machine} (d : Delta p P m t)
    (inc : ∀ x, P x → c.owned x) {a : Address} (ha : c.protected a) :
    (p.view t).byteAt a = (p.view m).byteAt a := d.view fun x hx => e.apart x (inc x hx) _ ha

theorem keepImage (e : Boundary c p s) (d : Delta p P s t) (inc : ∀ a, P a → c.owned a) :
    ImageMapped (p.view t) c.base := by
  intro j hj
  have len : image.length ≤ executableExtent := by decide +kernel
  exact (Delta.outside e d inc (.inl (region_contains_offset _ e.textValid j
    (Nat.lt_of_lt_of_le hj len)))).trans (e.image _ hj)


theorem ownedCell (e : Boundary c p s) (hk : k < c.q.input.length) (i : Nat) (hi : i < 4) :
    c.owned (address (cell c.list k) i) := by
  unfold cell address
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact region_contains_offset _ e.listValid _ (by change 4*k + i < 4*c.q.input.length; omega)

theorem written (e : Boundary c p s) (hk : k < c.q.input.length) (x : Address)
    (out : ∀ a, c.owned a → x ≠ p.physical a) :
    ∀ i < 4, x ≠ p.physical (cell c.list k) + word i := by
  intro i hi
  have h := out _ (ownedCell e hk i hi)
  rw [e.contiguous _ ⟨k,hk,rfl⟩ i hi] at h
  exact h

abbrev patch (c : Call) (p : Mapping) (s : Machine) (k : Nat) (v : Peer) :=
  patchU32 s (p.physical (cell c.list k)) v

theorem Delta.store (e : Boundary c p s) (d : Delta p c.owned s t)
    (hk : k < c.q.input.length) (v : Peer) : Delta p c.owned s (patch c p t k v) :=
  fun a h => (patchU32_outside _ _ _ _ (written e hk a h)).trans (d a h)

open KeepOutbound.RISCV64 (patchCell_byte)
theorem afterCell (e : Boundary c p s) (t : Machine) (hk : k < c.q.input.length) (v : Peer) :
    mappedBytes (p.view (patchU32 t (p.physical (cell c.list k)) v)) (cell c.list k) 4 = v := by
  let ram := p.view (patchU32 t (p.physical (cell c.list k)) v)
  have lane (i : Nat) (hi : i < 4) :
      ram.byteAt (cell c.list k + word i) = v.extractLsb' (8 * i) 8 := by
    change ((patchU32 t _ v).mem[(p.physical (cell c.list k + word i)).toNat]?).getD 0 = _
    rw [e.contiguous _ ⟨k,hk,rfl⟩ i hi,patchCell_byte t _ _ i hi];rfl
  have b0 : ram.byteAt (cell c.list k) = v.extractLsb' 0 8 := by simpa [word] using lane 0 (by decide)
  change mappedBytes ram (cell c.list k) 4 = _
  simp only [mappedBytes, BitVec.add_assoc]
  rw [b0,show 1#64 + 1#64 = 2#64 by decide,show 1#64 + 2#64 = 3#64 by decide,
    lane 1 (by decide),lane 2 (by decide),lane 3 (by decide)]
  simp only [Nat.reduceMul,BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]


theorem cellDistinct (e : Boundary c p s) (hl : l < c.q.input.length)
    (hk : k < c.q.input.length) (ne : k ≠ l) (i : Nat) (hi : i < 4) (j : Nat) (hj : j < 4) :
    p.physical (cell c.list l + word i) ≠ p.physical (cell c.list k) + word j := by
  intro eq
  have h : p.physical (address (cell c.list l) i) = p.physical (address (cell c.list k) j) :=
    eq.trans (e.contiguous _ ⟨k,hk,rfl⟩ j hj).symm
  exact cellApart _ e.valid hl hk (Ne.symm ne) ⟨i,hi⟩ ⟨j,hj⟩
    (e.injective _ _ (ownedCell e hl i hi) (ownedCell e hk j hj) h)

structure Data (c : Call) (p : Mapping) (s t : Machine) (xs : List Peer) : Prop where
  safe : Delta p c.owned s t
  contents : Contents (loadPeer p t) c.list xs
  length : xs.length = c.q.input.length

theorem Data.same (z : Data c p s t xs) (h : u.mem = t.mem) : Data c p s u xs := by
  refine ⟨z.safe.same h,?_,z.length⟩
  have same : loadPeer p u = loadPeer p t := by
    funext a
    apply mapped_equal
    intro i _
    change (u.mem[(p.physical (a+word i)).toNat]?).getD 0 = (t.mem[(p.physical (a+word i)).toNat]?).getD 0
    rw [h]
  rw [same]
  exact z.contents

theorem Data.set (e : Boundary c p s) (z : Data c p s t xs)
    (hk : k < c.q.input.length) (v : Peer) : Data c p s (patch c p t k v) (xs.set k v) := by
  refine ⟨Delta.store e z.safe hk v,?_,by simp [z.length]⟩
  have len := z.length
  unfold loadPeer patch
  intro l w hl
  rw [List.getElem?_set] at hl
  by_cases eq : k = l
  · subst l
    have lt : k < xs.length := len.symm ▸ hk
    simp [lt] at hl
    exact (afterCell e t hk v).trans hl
  · simp [eq] at hl
    have lt : l < c.q.input.length := len ▸ (List.getElem?_eq_some_iff.mp hl).choose
    rw [← z.contents l w hl]
    apply mapped_equal
    intro i hi
    change ((patchU32 t _ v).mem[(p.physical (cell c.list l + word i)).toNat]?).getD 0 = _
    rw [patchU32_outside _ _ _ _ (cellDistinct e lt hk eq i hi)];rfl


theorem Data.score (e : Boundary c p s) (z : Data c p s t xs) (hv : v ∈ c.q.input) :
    loadWord p t (field c.table v) = c.q.score v := by
  refine Eq.trans ?_ (e.scores v hv)
  apply mapped_equal
  intro j hj
  apply Delta.outside e z.safe (fun _ h => h)
  apply Or.inr
  apply Or.inr
  apply Or.inl
  unfold field word
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hi := e.valid.indexes v hv
  exact region_contains_offset _ e.tableValid _ (by
    change v.toNat * 184 + 160 + j < c.q.slots * 184
    omega)

end Libp2p.SortScore.RISCV64
