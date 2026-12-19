import Requirements.CheckEvent
import Proofs.RandomBlockMaterial

namespace Libp2p.CheckEvent
open Arm64

variable {a : Args} {p r x y : Word} {m n k i j : Nat}

theorem disjoint.flip (h : disjoint p m r n) : disjoint r n p m :=
  fun z b c => h z c b

theorem covers.slice (h : covers (p + word i) n x) (fit : i+n ≤ m) :
    covers p m x := by
  obtain ⟨j,hj,eq⟩ := h
  exact ⟨i+j, by omega, by rw [eq,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem covers.within (h : covers p n x) (fit : n ≤ m) : covers p m x := by
  obtain ⟨j,hj,eq⟩ := h
  exact ⟨j, by omega, eq⟩

def Unchanged (m t : Memory) (p : Word) (n : Nat) :=
  ∀ x, covers p n x → t.read8 x = m.read8 x

def Guarded (a : Args) (m t : Memory) (P : Word → Prop) :=
  ∀ x, a.data x → ¬P x → t.read8 x = m.read8 x

def Except (m t : Memory) (P : Word → Prop) :=
  ∀ x, ¬P x → t.read8 x = m.read8 x

variable {a : Args} {m t u : Memory} {p x v : Word} {i n k : Nat} {P : Word → Prop}

theorem Unchanged.refl (m : Memory) (p : Word) (n : Nat) : Unchanged m m p n :=
  fun _ _ => rfl

theorem Unchanged.trans (h : Unchanged m t p n) (g : Unchanged t u p n) : Unchanged m u p n :=
  fun x hx => (g x hx).trans (h x hx)

theorem Unchanged.part (h : Unchanged m t p n) (fit : i+k ≤ n) :
    Unchanged m t (p+word i) k := fun _ hx => h _ (hx.slice fit)

theorem Unchanged.whole (h : Unchanged m t p 8) : t.read64 p = m.read64 p := by
  have atByte (j : Nat) (hj : j < 8) := h _ ⟨j,hj,rfl⟩
  unfold Memory.read64
  rw [atByte 0 (by decide),atByte 1 (by decide),atByte 2 (by decide),atByte 3 (by decide),
    atByte 4 (by decide),atByte 5 (by decide),atByte 6 (by decide),atByte 7 (by decide)]

theorem Except.region (h : Except m t P) (off : ∀ x, covers p n x → ¬ P x) :
    Unchanged m t p n := fun x hx => h x (off x hx)

theorem Except.store (m : Memory) (p v : Word) :
    Except m (m.write64 p v) (covers p 8) := by
  intro x hx
  have ne (j : Nat) (hj : j < 8) : x ≠ p+word j := fun eq => hx ⟨j,hj,eq⟩
  have h0 : x ≠ p := by simpa [word] using ne 0 (by decide)
  simp [Memory.read8, Memory.write64, Memory.write8,h0,ne 1 (by decide),ne 2 (by decide),
    ne 3 (by decide),ne 4 (by decide),ne 5 (by decide),ne 6 (by decide),ne 7 (by decide)]

theorem keepStore (m : Memory) (v : Word) (h : disjoint p 8 x n) :
    Unchanged m (m.write64 p v) x n := (Except.store m p v).region h.flip

def Untouched (a : Args) (m t : Memory) := ∀ x, a.data x → t.read8 x = m.read8 x


theorem Args.readData {a : Args} {p : Word} (h : a.readable p) :
    ∀ x, covers p 8 x → a.data x := by
  intro x hx
  rcases h with rfl | ⟨i,hi,_,rfl⟩ | ⟨i,hi,_,rfl⟩
  · exact .inr (.inl hx)
  · exact .inl (hx.slice hi)
  · exact .inr (.inr (hx.slice hi))

theorem Inputs.transfer {a : Args} {f g : Word → Word} {b d : Word → Byte}
    (h : Inputs a f b) (words : ∀ p, a.readable p → g p = f p)
    (bytes : ∀ p, a.data p → d p = b p) : Inputs a g d where
  extent := (words _ (.inl rfl)).trans h.extent
  family seen safe := (words _ (.inr (.inl ⟨24,by omega,by decide,rfl⟩))).trans (h.family seen safe)
  port seen safe := (words _ (.inr (.inl ⟨32,by omega,by decide,rfl⟩))).trans (h.port seen safe)
  owns2_2 seen _safe := (words _ (.inr (.inl ⟨0, _safe, by decide, rfl⟩))).trans (h.owns2_2 seen _safe)
  owns7_7 seen _safe := (words _ (.inr (.inl ⟨8, _safe, by decide, rfl⟩))).trans (h.owns7_7 seen _safe)
  owns22_22 seen _safe := (words _ (.inr (.inl ⟨24, _safe, by decide, rfl⟩))).trans (h.owns22_22 seen _safe)
  owns38_38 seen _safe := (words _ (.inr (.inl ⟨56, _safe, by decide, rfl⟩))).trans (h.owns38_38 seen _safe)
  owns40_40 seen _safe := (words _ (.inr (.inl ⟨112, _safe, by decide, rfl⟩))).trans (h.owns40_40 seen _safe)
  owns43_43 seen _safe := (words _ (.inr (.inr ⟨1520, by decide, by decide, rfl⟩))).trans (h.owns43_43 seen _safe)
  owns53_53 seen _safe := (words _ (.inr (.inl ⟨32, _safe, by decide, rfl⟩))).trans (h.owns53_53 seen _safe)
  owns60_60 off n seen _safe := (words _ (.inr (.inl ⟨off, _safe.1, _safe.2, rfl⟩))).trans (h.owns60_60 off n seen _safe)
  owns65_65 off n pos len seen _safe := (bytes _ ((.inl ⟨pos, _safe, rfl⟩))).trans (h.owns65_65 off n pos len seen _safe)
  owns78_78 seen _safe := (words _ (.inr (.inl ⟨24, _safe, by decide, rfl⟩))).trans (h.owns78_78 seen _safe)
  owns90_90 seen _safe := (words _ (.inr (.inl ⟨16, _safe, by decide, rfl⟩))).trans (h.owns90_90 seen _safe)
  owns98_98 seen _safe := (words _ (.inr (.inl ⟨16, _safe, by decide, rfl⟩))).trans (h.owns98_98 seen _safe)
  owns107_107 seen _safe := (words _ (.inr (.inl ⟨16, _safe, by decide, rfl⟩))).trans (h.owns107_107 seen _safe)
  owns110_110 seen _safe := (words _ (.inr (.inl ⟨56, _safe, by decide, rfl⟩))).trans (h.owns110_110 seen _safe)
  owns115_117 seen _safe := (words _ (.inr (.inr ⟨696, by decide, by decide, rfl⟩))).trans (h.owns115_117 seen _safe)
  owns115_118 seen _safe := (words _ (.inr (.inl ⟨64, _safe, by decide, rfl⟩))).trans (h.owns115_118 seen _safe)
  owns125_125 seen _safe := (words _ (.inr (.inl ⟨24, _safe, by decide, rfl⟩))).trans (h.owns125_125 seen _safe)
  owns132_132 seen _safe := (words _ (.inr (.inl ⟨24, _safe, by decide, rfl⟩))).trans (h.owns132_132 seen _safe)
  owns143_143 seen _safe := (words _ (.inr (.inl ⟨16, _safe, by decide, rfl⟩))).trans (h.owns143_143 seen _safe)
  owns152_152 seen _safe := (words _ (.inr (.inl ⟨16, _safe, by decide, rfl⟩))).trans (h.owns152_152 seen _safe)
  owns155_155 seen _safe := (words _ (.inr (.inr ⟨1216, by decide, by decide, rfl⟩))).trans (h.owns155_155 seen _safe)
  owns158_158 seen _safe := (words _ (.inr (.inl ⟨24, _safe, by decide, rfl⟩))).trans (h.owns158_158 seen _safe)
  owns166_166 seen _safe := (words _ (.inr (.inl ⟨16, _safe, by decide, rfl⟩))).trans (h.owns166_166 seen _safe)
  owns175_175 seen _safe := (words _ (.inr (.inl ⟨24, _safe, by decide, rfl⟩))).trans (h.owns175_175 seen _safe)
  owns180_180 seen _safe := (words _ (.inr (.inr ⟨688, by decide, by decide, rfl⟩))).trans (h.owns180_180 seen _safe)
  owns180_183 seen _safe := (words _ (.inr (.inl ⟨32, _safe, by decide, rfl⟩))).trans (h.owns180_183 seen _safe)
  owns186_188 seen _safe := (words _ (.inr (.inl ⟨40, _safe, by decide, rfl⟩))).trans (h.owns186_188 seen _safe)
  owns191_193 seen _safe := (words _ (.inr (.inl ⟨48, _safe, by decide, rfl⟩))).trans (h.owns191_193 seen _safe)
  owns200_200 seen _safe := (words _ (.inr (.inl ⟨24, _safe, by decide, rfl⟩))).trans (h.owns200_200 seen _safe)
  owns203_203 seen _safe := (words _ (.inr (.inl ⟨32, _safe, by decide, rfl⟩))).trans (h.owns203_203 seen _safe)
  owns212_212 seen _safe := (words _ (.inr (.inr ⟨1520, by decide, by decide, rfl⟩))).trans (h.owns212_212 seen _safe)
  owns215_215 seen _safe := (words _ (.inr (.inl ⟨56, _safe, by decide, rfl⟩))).trans (h.owns215_215 seen _safe)

end Libp2p.CheckEvent
