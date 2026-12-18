import Proofs.OnOpenStreamRISCV64Frame
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)

theorem spillChange (e : Boundary c p s) : Delta p c.localMem.Contains s (spills c p s) := by
  have d0 := Delta.refl p c.localMem.Contains s
  have d1 := Delta.set e d0 (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8)) (fun _ g => framePart e (i:=8) (by decide) g) c.caller
  have d2 := Delta.set e d1 (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16)) (fun _ g => framePart e (i:=16) (by decide) g) c.state
  have d3 := Delta.set e d2 (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24)) (fun _ g => framePart e (i:=24) (by decide) g) c.request
  have d4 := Delta.set e d3 (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32)) (fun _ g => framePart e (i:=32) (by decide) g) c.actions
  exact d4

theorem tailPart {x : Address} {i : Nat} (lo : 40 ≤ i) (hi : i+8 ≤ 128)
    (a : AtByte (c.frame+word i) 8 x) : c.tail x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := a
  exact ⟨i+j,by omega,by omega,by unfold address word; rw [address_offset]⟩

theorem tailLocal (e : Boundary c p s) {a : Word} (h : c.tail a) : c.localMem.Contains a := by
  obtain ⟨i,_,hi,rfl⟩ := h
  exact region_contains_offset _ e.frameValid _ hi

theorem restOwned (e : Boundary c p s) (x : Word) (h : c.rest x) : c.owned x :=
  h.imp (tailLocal e) id

theorem ownedChange (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t) :
    Delta p c.owned s t :=
  ((spillChange e).widen (fun _ g => .inl g)).chain h (restOwned e)

theorem savedAt (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t)
    (i : Nat) (hi : i+8 ≤ 40) : loadWord p t (c.frame+word i) = loadWord p (spills c p s) (c.frame+word i) := by
  apply Delta.read e d (restOwned e) (fun _ a => .inl (framePart e (i:=i) (by omega) a))
  intro x hx
  have here := framePart e (i:=i) (by omega) hx
  rintro (⟨k,hk,hk',eq⟩|away)
  · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
    unfold address word at eq; bv_omega
  · exact e.reserved _ here away

theorem readLater (e : Boundary c p s) (m : Machine) (i j : Nat)
    (hi : i+8 ≤ j) (hj : j+8 ≤ 128) (ok : c.writable (c.frame+word j)) (v : Word) :
    loadWord p (storeWord p m (c.frame+word j) v) (c.frame+word i) = loadWord p m (c.frame+word i) := by
  apply preserved e ok (fun _ a => .inl (framePart e (i:=i) (by omega) a))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  unfold word at eq; bv_omega

theorem keep8 (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) :
    loadWord p t (c.frame+8) = c.caller := by
  have a := savedAt e d 8 (by decide)
  unfold spills at a
  have a := a.trans (readLater e _ 8 32 (by decide) (by decide) (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32)) _)
  have a := a.trans (readLater e _ 8 24 (by decide) (by decide) (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24)) _)
  have a := a.trans (readLater e _ 8 16 (by decide) (by decide) (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16)) _)
  exact a.trans (latest e _ (.inl ⟨8,by decide,by decide,rfl⟩ : c.writable (c.frame+8)) _)

theorem keep16 (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) :
    loadWord p t (c.frame+16) = c.state := by
  have a := savedAt e d 16 (by decide)
  unfold spills at a
  have a := a.trans (readLater e _ 16 32 (by decide) (by decide) (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32)) _)
  have a := a.trans (readLater e _ 16 24 (by decide) (by decide) (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24)) _)
  exact a.trans (latest e _ (.inl ⟨16,by decide,by decide,rfl⟩ : c.writable (c.frame+16)) _)

theorem keep24 (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) :
    loadWord p t (c.frame+24) = c.request := by
  have a := savedAt e d 24 (by decide)
  unfold spills at a
  have a := a.trans (readLater e _ 24 32 (by decide) (by decide) (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32)) _)
  exact a.trans (latest e _ (.inl ⟨24,by decide,by decide,rfl⟩ : c.writable (c.frame+24)) _)

theorem keep32 (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) :
    loadWord p t (c.frame+32) = c.actions := by
  have a := savedAt e d 32 (by decide)
  unfold spills at a
  exact a.trans (latest e _ (.inl ⟨32,by decide,by decide,rfl⟩ : c.writable (c.frame+32)) _)

theorem requestAt (e : Boundary c p s) (h : Delta p c.owned s t)
    (i : Nat) (hi : i+8 ≤ 40) :
    loadWord p t (c.request+word i) = loadWord p s (c.request+word i) := by
  apply mapped_equal
  intro j hj
  apply Delta.outside e h (fun _ a => a)
  apply Or.inr; apply Or.inl
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.requestValid _ (show i+j < 40+bytes c.q by omega)

theorem statePart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ c.q.extent) {x : Address}
    (ha : AtByte (c.state+word i) 8 x) : c.stateMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.stateValid _ (show i+j < c.q.extent by omega)


end Libp2p.OnOpenStream.RISCV64
