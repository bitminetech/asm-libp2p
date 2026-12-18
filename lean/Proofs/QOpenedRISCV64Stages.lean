import Proofs.QOpenedRISCV64Ranges
noncomputable section
namespace Libp2p.QOpened.RISCV64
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


variable {m h : Machine}

theorem nextLive (e : Boundary c p s) {i : Fin 80} (h : Stable p s t)
    (d : Delta p c.rest (spills c p s) t) (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    Live c p s t i := ⟨h,keepImage e (ownedChange e d) (fun _ h => h),pc⟩

theorem frameBytes (_e : Boundary c p s) {x : Address} (i : Nat) (_hi : i+8 ≤ 128)
    (h : (⟨c.frame+word i,8⟩ : Region).Contains x) : AtByte (c.frame+word i) 8 x := by
  change (c.frame+word i).toNat ≤ x.toNat ∧ x.toNat < (c.frame+word i).toNat+8 at h
  let j := x.toNat-(c.frame+word i).toNat
  have eq := congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le h.1)
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at eq
  exact ⟨⟨j,by unfold j;omega⟩,eq.symm⟩


def Call.later (c : Call) (x : Address) :=
  c.nested.Contains x ∨ ∃ i, 48 ≤ i ∧ i+8 ≤ 128 ∧ AtByte (c.frame+word i) 8 x

theorem laterRest {x : Address} (hx : c.later x) : c.rest x := by
  rcases hx with n|⟨_,lo,hi,h⟩
  · exact .inr (.inr (.inr n))
  · exact .inl (tailPart (by omega) hi h)

theorem laterWrite (e : Boundary c p s) (d : Delta p c.later m t)
    (i : Nat) (lo : 48 ≤ i) (hi : i+8 ≤ 128) (ha : i % 8 = 0) (v : Word) :
    Delta p c.later m (storeWord p t (c.frame+word i) v) :=
  Delta.set e d (stackWrite i ha hi) (fun _ h => .inr ⟨i,lo,hi,h⟩) v

theorem savedRest (e : Boundary c p s) :
    Delta p c.rest (spills c p s) (saved c p s) :=
  packet e (Delta.refl _ _ _) 40 (by decide) (by decide) (by decide) c.q.wire

theorem lookupLater (e : Boundary c p s) :
    Delta p c.later (saved c p s) (lookupMem c p s) :=
  laterWrite e (Delta.refl _ _ _) 56 (by decide) (by decide) (by decide) c.q.tag

theorem lookupChanges (e : Boundary c p s) (f : Searched c p s h) :
    Delta p c.later (saved c p s) h := by
  unfold Searched at f
  split at f
  · rw [f]
    exact laterWrite e (Delta.refl _ _ _) 72 (by decide) (by decide) (by decide) (inbound c.q)
  apply Delta.chain (lookupLater e) (Q:=c.later) _ (fun _ h => h)
  intro k hk
  apply f.2
  rintro r hr ⟨x,g,eq⟩
  apply hk x _ eq.symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact .inl (e.lookupSpace _ g)
  · exact .inr ⟨48,by decide,by decide,frameBytes e 48 (by decide) g⟩

theorem lookupRest (e : Boundary c p s) (f : Searched c p s h) :
    Delta p c.rest (spills c p s) h :=
  (savedRest e).chain (lookupChanges e f) (fun _ a => laterRest a)

theorem laterWire (e : Boundary c p s) (d : Delta p c.later (saved c p s) h) :
    loadWord p h (c.frame+40) = c.q.wire := by
  apply Eq.trans _ (latest e (spills c p s) (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40)) c.q.wire)
  apply Delta.read e d (fun _ h => restOwned e _ (laterRest h))
    (fun _ h => .inl (framePart e (i:=40) (by decide) h))
  intro x hx
  rintro (n|⟨i,lo,hi,hit⟩)
  · exact e.reserved _ (framePart e (i:=40) (by decide) hx) (.inr (.inr n))
  · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
    obtain ⟨⟨k,hk⟩,eq⟩ := hit
    unfold word at eq
    bv_omega

theorem savedState (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ c.q.extent) :
    loadWord p (saved c p s) (c.state+word i) = loadWord p s (c.state+word i) := by
  have st := Delta.set e (spillChange e) (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))
    (fun _ g => framePart e (i:=40) (by decide) g) c.q.wire
  exact Delta.read e st (fun _ g => .inl g)
    (fun _ a => .inr (.inl (statePart e hi a))) (fun _ a => e.disjoint _ (statePart e hi a))

theorem laterState (e : Boundary c p s) (d : Delta p c.later (saved c p s) h)
    (i : Nat) (hi : i+8 ≤ c.q.extent) :
    loadWord p h (c.state+word i) = loadWord p s (c.state+word i) := by
  apply Eq.trans _ (savedState e i hi)
  apply Delta.read e d (fun _ g => restOwned e _ (laterRest g))
    (fun _ a => .inr (.inl (statePart e hi a)))
  intro x a
  rintro (n|⟨j,_,hj,hit⟩)
  · exact e.privateStack _ n (statePart e hi a)
  · exact e.disjoint _ (statePart e hi a) (framePart e hj hit)


end Libp2p.QOpened.RISCV64
