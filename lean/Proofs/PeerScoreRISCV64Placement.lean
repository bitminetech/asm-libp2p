import Models.PeerScoreRISCV64Calls
import Proofs.PeerScoreRISCV64Fields
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}


variable {b ret a : Word} {length : Nat} {bytes : List (BitVec 8)}

theorem Text.loaded (lib : Text c p s b ret length bytes) (e : Boundary c p s)
    (h : Same c p s t) :
    ∀ i < bytes.length, (p.view t).byteAt (b + word i) = bytes[i]! := by
  intro i hi
  have bound := Nat.lt_of_lt_of_le hi lib.span
  rw [← lib.image i hi]
  unfold Placement.view
  simp only [e.flat,h _ (lib.ordinary i bound) (lib.apart i bound)]

theorem Call.localAt (c : Call) (j : Nat) (bound : j < 176) (align : j % 8 = 0) :
    c.localWord (c.frame + word j) := ⟨j,bound,align,rfl⟩

theorem Boundary.frameValue (e : Boundary c p s) :
    c.frame.toNat = c.stack.toNat - 176 := by
  have space := e.space
  rw [Call.frame,BitVec.toNat_sub]
  change (2^64 - 176 + c.stack.toNat) % 2^64 = _
  omega

theorem Boundary.frameAligned (e : Boundary c p s) : c.frame.toNat % 16 = 0 := by
  have a := e.stackAligned
  have h := e.space
  rw [e.frameValue]
  omega

theorem Boundary.stackRange (e : Boundary c p s) {i n : Nat} (bound : i + n ≤ 176) :
    (⟨c.frame + word i,n⟩ : Region).Valid := by
  have space := e.space
  have value := e.frameValue
  change (c.frame + word i).toNat + n ≤ 2^64
  rw [BitVec.toNat_add,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem Boundary.slotAligned (e : Boundary c p s) (i : Nat) (mod : i % 8 = 0) :
    (c.frame + word i).toNat % 8 = 0 :=
  aligned_offset c.frame i (by have := e.frameAligned; omega) mod

theorem Boundary.stateRange (e : Boundary c p s) : (⟨c.a.state,c.a.extent⟩ : Region).Valid :=
  Nat.le_of_lt e.geometry.stateRange

theorem Same.size (h : Same c p s t) (e : Boundary c p s) :
    (loadWord p t c.a.state).toNat = c.a.extent := by
  have read : c.a.readable c.a.state 8 := by
    simpa [word] using e.geometry.headerRead (k:=0) (by decide)
  exact (congrArg BitVec.toNat (h.input e read)).trans e.inputs.sizeWord

theorem Boundary.codeApart (e : Boundary c p s) (out : c.localWord a)
    {n : Nat} {x : Word} (sep : ∀ i < n, ¬c.owned (x + word i)) :
    ∀ i < n, ∀ j < 8, p.physical (x + word i) ≠ p.physical a + word j := by
  intro i hi j hj eq
  rw [e.flat,e.flat] at eq
  exact sep i hi (eq.symm ▸ wordOwned e (.inl out) j hj)

theorem Boundary.stateApart (e : Boundary c p s) (out : c.localWord a) :
    ∀ i < c.a.extent, ∀ j < 8, p.physical (c.a.state + word i) ≠ p.physical a + word j := by
  intro i hi j hj eq
  rw [e.flat,e.flat] at eq
  exact e.stackApart _ (e.slot _ out _ ⟨j,hj,rfl⟩) (.inl ⟨i,hi,eq.symm⟩)

theorem Boundary.dataApart (e : Boundary c p s) (out : c.localWord a)
    {x : Word} {n : Nat} (read : c.a.readable x n) :
    ∀ i < n, ∀ j < 8, p.physical (x + word i) ≠ p.physical a + word j := by
  intro i hi j hj eq
  rw [e.flat,e.flat] at eq
  exact e.stackApart _ (e.slot _ out _ ⟨j,hj,rfl⟩)
    ((e.geometry.spanRead read).2 _ ⟨i,hi,eq.symm⟩)

theorem Boundary.slotApart (e : Boundary c p s) {i j : Nat}
    (left : i < 176) (right : j < 176) (distinct : i ≠ j) (x : i % 8 = 0) (y : j % 8 = 0) :
    ∀ u < 8, ∀ v < 8, p.physical (c.frame + word i + word u) ≠
      p.physical (c.frame + word j) + word v := by
  intro u hu v hv eq
  rw [e.flat,e.flat] at eq
  have ne : c.frame + word j ≠ c.frame + word i := by
    intro same
    rw [BitVec.add_comm c.frame _,BitVec.add_comm c.frame _] at same
    have eq' := congrArg (· - c.frame) same
    simp only [BitVec.add_sub_cancel] at eq'
    have h := congrArg BitVec.toNat eq'
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show i < 2^64 by omega)] at h
    omega
  exact e.isolated _ (c.localAt _ right y) _ (c.localAt _ left x) ne _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩

end Libp2p.PeerScore.RISCV64
