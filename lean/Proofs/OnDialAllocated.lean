import Proofs.OnDialReference

namespace Libp2p.OnDial

open ConnNew (slot rx)

def View {M : Type} (get : M → Word → Word) (base out : Word) (z : ConnNew.Request)
    (m : M) (table : Word) : Prop :=
  get m out = ConnNew.offset z ∧
  (ConnNew.offset z ≠ 0 → ConnNew.quic z = 0 → get m (base + ConnNew.offset z) = ConnNew.header z ∧
    get m (base+1296) = table)

inductive Updated (base : Word) (z : ConnNew.Request) : Word → Prop
  | row (i : Nat) (lo : 8 ≤ i) (align : i%8 = 0) (hi : i+8 ≤ 1680) :
      Updated base z (base+slot z+word i)
  | live : Updated base z (base+1584)

def Visible (base out : Word) (z : ConnNew.Request) (a : Word) :=
  a = out ∨ a = base + slot z ∨ a = base + 1296

theorem readAllocation {M : Type} (write : M → Word → Word → M)
    (get : M → Word → Word) (reserve buffer : M → M) (base out : Word)
    (z : ConnNew.Request) (m : M) (table : Word)
    (empty : get (reserve m) out = slot z)
    (latest : ∀ n, get (write n out 0) out = 0)
    (value : get (buffer (reserve m)) out = slot z)
    (head : slot z ≠ 0 → get (buffer (reserve m)) (base+slot z) = ConnNew.header z)
    (start : get (buffer (reserve m)) (base+1296) = table)
    (kept : slot z ≠ 0 → ∀ n a b w, Visible base out z a → Updated base z b →
      get (write n b w) a = get n a) :
    View get base out z (ConnNew.reference write reserve buffer base out z m) table := by
  by_cases no : slot z = 0
  · have off : ConnNew.offset z = 0 := by simp [ConnNew.offset,no]
    rw [ConnNew.reference,if_pos no,View,off]
    exact ⟨empty.trans no,fun h => False.elim (h rfl)⟩
  rw [ConnNew.reference,if_neg no]
  by_cases t : ConnNew.quic z = 0
  case neg =>
    rw [if_pos t,View,show ConnNew.offset z = slot z by rw [ConnNew.offset,if_neg (fun h => t h.1)]]
    refine ⟨?_,fun _ eq => False.elim (t eq)⟩
    have h : Visible base out z out := .inl rfl
    unfold ConnNew.publish
    dsimp only
    erw [kept no _ _ _ _ h .live,
      kept no _ _ _ _ h (.row 64 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 1544 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 1464 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 1520 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 16 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 8 (by decide) (by decide) (by decide))]
    exact empty
  rw [if_neg (fun h => h t)]
  by_cases fail : rx z = 0
  · rw [if_pos fail,View,show ConnNew.offset z = 0 by simp [ConnNew.offset,t,fail]]
    exact ⟨latest _,fun h => False.elim (h rfl)⟩
  have pub (a : Word) (h : Visible base out z a) :
      get (ConnNew.publish write base z (write (buffer (reserve m)) (base+slot z+128) (rx z))) a =
      get (buffer (reserve m)) a := by
    unfold ConnNew.publish
    dsimp only
    erw [kept no _ _ _ _ h .live,
      kept no _ _ _ _ h (.row 64 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 1544 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 1464 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 1520 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 16 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 8 (by decide) (by decide) (by decide)),
      kept no _ _ _ _ h (.row 128 (by decide) (by decide) (by decide))]
  rw [if_neg fail,View,show ConnNew.offset z = slot z by rw [ConnNew.offset,if_neg (fun h => fail h.2)]]
  exact ⟨(pub _ (.inl rfl)).trans value, fun _ _ =>
    ⟨(pub _ (.inr (.inl rfl))).trans (head no),(pub _ (.inr (.inr rfl))).trans start⟩⟩

theorem locate {z : ConnNew.Request} (v : ConnNew.Valid z) (nz : slot z ≠ 0)
    {p a : Word} (h : Updated p z a) :
    ∃ i : Nat, a = p + word i ∧ HeapAlloc.Slot z.heap i ∧ 1304 ≤ i ∧
      (i+8 ≤ (slot z).toNat ∨ (slot z).toNat + 8 ≤ i) := by
  obtain ⟨lo,hi⟩ := ConnNew.range v (ConnNew.inside nz)
  have aligned : (slot z).toNat % 8 = 0 := by
    obtain ⟨i,_,eq⟩ := ConnNew.inside nz
    rw [eq,AllocSlot.atIndex,ConnNew.stride v, BitVec.toNat_ofNat]
    have ok := v.table.2.1
    omega
  unfold HeapAlloc.Slot HeapAlloc.Request.extent
  cases h with
  | live => exact ⟨1584,rfl,⟨by decide,by omega⟩,by decide,.inl (by omega)⟩
  | row i a b c =>
    refine ⟨(slot z).toNat+i, ?_, ⟨by omega, by omega⟩,by omega,.inr (by omega)⟩
    simp [word,BitVec.ofNat_add,BitVec.add_assoc]

end Libp2p.OnDial
