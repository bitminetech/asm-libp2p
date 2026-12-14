import Proofs.KeepOutboundARM64Memory

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)

theorem stackByte {k : Nat} (hk : k < 14) {a : Address} (ha : Span (c.stackAt k) 8 a) :
    StackByte c a := by
  obtain ⟨i,hi,rfl⟩ := ha
  exact ⟨8*k+i,by omega,by rw [Context.stackAt,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem listByte {k : Nat} (hk : k < c.input.peers.length) (ha : Span (c.cell k) 4 a) :
    ListByte c a := by
  obtain ⟨i,hi,rfl⟩ := ha
  exact ⟨4*k+i,by omega,by rw [Context.cell,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem bounded (e : Entry c s) : c.input.peers.length ≤ 65535 :=
  Nat.le_trans e.listSize e.layout.countBound

theorem inArray (e : Entry c s) (h : ListByte c a) : Span c.array 262144 a := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,by have := bounded e;omega,rfl⟩

theorem stackApart {k l : Nat} (hk : k < 14) (hl : l < 14) (ne : k ≠ l)
    (i j : Fin 8) :
    c.stackAt k + BitVec.ofNat 64 i.val ≠ c.stackAt l + BitVec.ofNat 64 j.val := by
  rw [Context.stackAt,Context.stackAt,BitVec.add_assoc,BitVec.add_assoc,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj c.stack).mp eq)
  have := i.isLt
  have := j.isLt
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem cellApart (e : Entry c s) {k l : Nat} (hk : k < c.input.peers.length)
    (hl : l < c.input.peers.length) (ne : k ≠ l) (i j : Fin 4) :
    c.cell k + BitVec.ofNat 64 i.val ≠ c.cell l + BitVec.ofNat 64 j.val := by
  rw [Context.cell,Context.cell,BitVec.add_assoc,BitVec.add_assoc,
    ← BitVec.ofNat_add,← BitVec.ofNat_add]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj c.array).mp eq)
  have := bounded e
  have := i.isLt
  have := j.isLt
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  omega

theorem noStackCode (e : Entry c s) {k : Nat} (hk : k < 14) :
    ∀ i : Fin 8, ¬CodeByte c.base (c.stackAt k + BitVec.ofNat 64 i.val) :=
  fun i => e.stackApart _ (stackByte hk ⟨_,i.isLt,rfl⟩)

theorem stackAligned (e : Entry c s) (k : Nat) : (c.stackAt k).toNat % 8 = 0 := by
  rw [Context.stackAt,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  have := e.frameAligned
  omega

theorem stackFits (e : Entry c s) {k : Nat} (hk : k < 14) : (c.stackAt k).toNat + 8 ≤ 2^64 := by
  have := e.stackSpan
  rw [Context.stackAt,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 8*k < 2^64),
    Nat.mod_eq_of_lt (by omega)]
  omega

structure Frame (c : Context) (s : State) (m : Memory) : Prop where
  image : HasImage c.base m
  outside : Outside c s.mem m
  perms : Permissions s.mem m
  readable : ∀ a n, s.mem.canRead a n = true → m.canRead a n = true
  writable : ∀ a n, s.mem.canWrite a n = true → m.canWrite a n = true

theorem Frame.initial (e : Entry c s) : Frame c s s.mem :=
  ⟨e.image,fun _ _ _ => rfl,fun _ => rfl,fun _ _ h => h,fun _ _ h => h⟩

theorem Frame.stackWrite (h : Frame c s m) (e : Entry c s) {k : Nat} (hk : k < 14) (v : Address) :
    Frame c s (m.write64 (c.stackAt k) v) := by
  refine ⟨write64_code _ h.image (noStackCode e hk),?_,?_,?_,?_⟩
  · intro a out other
    rw [write64_outside]
    · exact h.outside a out other
    · exact fun j eq => out (stackByte hk ⟨_,j.isLt,eq⟩)
  · intro a
    simp only [Memory.write64,write8_perm]
    exact h.perms a
  · intro a n h₁
    exact write64_readable _ _ _ _ _ (h.readable a n h₁)
  · intro a n h₁
    rw [write64_writable]
    exact h.writable a n h₁

theorem Frame.nodeEq (h : Frame c s m) (e : Entry c s)
    (inside : ∀ a, Span b 8 a → NodeByte c a) : m.read64 b = s.mem.read64 b := by
  apply Agree.read64
  intro a ha
  have sep := e.nodeApart a (inside a ha)
  exact h.outside a sep.1 (fun bad => sep.2 (inArray e bad))

theorem Contents.stackWrite {ps : List Peer} (h : Contents c m ps) (e : Entry c s)
    {k : Nat} (hk : k < 14) (v : Address)
    (len : ps.length = c.input.peers.length) : Contents c (m.write64 (c.stackAt k) v) ps := by
  intro i w cell
  have hi : i < c.input.peers.length := len ▸ (List.getElem?_eq_some_iff.mp cell).choose
  rw [← h i w cell]
  apply Agree.read32
  intro a ha
  exact write64_outside _ _ _ _ (fun j eq =>
    (e.arrayApart _ (inArray e (listByte hi ha))).1 (stackByte hk ⟨_,j.isLt,eq⟩))

end Libp2p.KeepOutbound.ARM64
