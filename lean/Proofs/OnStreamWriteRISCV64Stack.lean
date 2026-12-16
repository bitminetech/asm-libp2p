import Proofs.OnStreamWriteRISCV64Start
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

open SeenFind (AtByte)

theorem spillChange (e : Boundary c p s) : Delta p c.localMem.Contains s (spills c p s) := by
  have step {a : Word} {m : Machine} (d : Delta p c.localMem.Contains s m)
      (ok : c.writable a) (v : Word) := Delta.word e d ok (stackWord e ok) v
  exact step (step (step (step (Delta.refl _ _ _) (.inl rfl : c.writable (c.frame)) c.caller) (.inr (.inl rfl) : c.writable (c.frame+16)) c.state) (.inr (.inr (.inl rfl)) : c.writable (c.frame+24)) c.request) (.inr (.inr (.inr (.inl rfl))) : c.writable (c.frame+32)) c.actions

theorem tailPart {x : Address} {i : Nat} (lo : 40 ≤ i) (hi : i+8 ≤ 80)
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

theorem afterCheck (check : CheckMem c p s t) :
    Delta p (fun x => c.tail x ∨ c.lookup.wholeFrame.Contains x) (spills c p s) t := by
  intro a ha
  apply check.1
  rintro g hg ⟨x,hx,h⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  apply ha x _ h.symm
  rcases hg with rfl|rfl
  · exact .inr hx
  · change (c.frame+56#64).toNat ≤ x.toNat ∧ x.toNat < (c.frame+56#64).toNat + 8 at hx
    left
    let j := x.toNat - (c.frame+56#64).toNat
    have h1 : j < 8 := by unfold j; omega
    refine ⟨56+j,by omega,by omega,?_⟩
    have eq : x = (c.frame+56#64) + word j := by unfold word j; bv_omega
    rw [address,word,BitVec.ofNat_add,← BitVec.add_assoc]
    exact eq

theorem checkRest (check : CheckMem c p s t) : Delta p c.rest (spills c p s) t :=
  (afterCheck check).widen (fun _ h => h.imp_right fun a => .inl a)

theorem checkWork (e : Boundary c p s) (check : CheckMem c p s t) : Delta p c.work s t :=
  ((spillChange e).widen (fun _ g => .inl g)).chain (afterCheck check)
    (fun _ h => h.imp_left (tailLocal e))

theorem readField (e : Boundary c p s) (d : Delta p c.work s t) {a : Address} (h : c.field a) :
    loadWord p t a = loadWord p s a := by
  apply mapped_equal
  intro i hi
  exact d.view (e.fieldApart _ h i hi)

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
    (hi : i+8 ≤ j) (hj : j+8 ≤ 80) (ok : c.writable (c.frame+word j)) (v : Word) :
    loadWord p (storeWord p m (c.frame+word j) v) (c.frame+word i) = loadWord p m (c.frame+word i) := by
  apply preserved e ok (fun _ a => .inl (framePart e (i:=i) (by omega) a))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  unfold word at eq; bv_omega

theorem keep0 (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) :
    loadWord p t (c.frame) = c.caller := by
  have a := savedAt e d 0 (by decide)
  unfold spills at a
  have a := a.trans (readLater e _ 0 32 (by decide) (by decide) (.inr (.inr (.inr (.inl rfl))) : c.writable (c.frame+32)) _)
  have a := a.trans (readLater e _ 0 24 (by decide) (by decide) (.inr (.inr (.inl rfl)) : c.writable (c.frame+24)) _)
  have a := a.trans (readLater e _ 0 16 (by decide) (by decide) (.inr (.inl rfl) : c.writable (c.frame+16)) _)
  simp only [word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at a
  exact a.trans (latest e _ (.inl rfl : c.writable (c.frame)) _)

theorem keep16 (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) :
    loadWord p t (c.frame+16) = c.state := by
  have a := savedAt e d 16 (by decide)
  unfold spills at a
  have a := a.trans (readLater e _ 16 32 (by decide) (by decide) (.inr (.inr (.inr (.inl rfl))) : c.writable (c.frame+32)) _)
  have a := a.trans (readLater e _ 16 24 (by decide) (by decide) (.inr (.inr (.inl rfl)) : c.writable (c.frame+24)) _)
  exact a.trans (latest e _ (.inr (.inl rfl) : c.writable (c.frame+16)) _)

theorem keep24 (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) :
    loadWord p t (c.frame+24) = c.request := by
  have a := savedAt e d 24 (by decide)
  unfold spills at a
  have a := a.trans (readLater e _ 24 32 (by decide) (by decide) (.inr (.inr (.inr (.inl rfl))) : c.writable (c.frame+32)) _)
  exact a.trans (latest e _ (.inr (.inr (.inl rfl)) : c.writable (c.frame+24)) _)

theorem keep32 (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t) :
    loadWord p t (c.frame+32) = c.actions := by
  have a := savedAt e d 32 (by decide)
  unfold spills at a
  exact a.trans (latest e _ (.inr (.inr (.inr (.inl rfl))) : c.writable (c.frame+32)) _)


end Libp2p.OnStreamWrite.RISCV64
