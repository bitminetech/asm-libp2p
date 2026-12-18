import Proofs.OnOpenStreamRISCV64Ranges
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


variable {m h : Machine}

theorem nextLive (e : Boundary c p s) {i : Fin 91} (h : Stable p s t)
    (d : Delta p c.rest (spills c p s) t) (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    Live c p s t i := ⟨h,keepImage e (ownedChange e d) (fun _ h => h),pc⟩

theorem frameBytes (_e : Boundary c p s) {x : Address} (i : Nat) (_hi : i+8 ≤ 128)
    (h : (⟨c.frame+word i,8⟩ : Region).Contains x) : AtByte (c.frame+word i) 8 x := by
  change (c.frame+word i).toNat ≤ x.toNat ∧ x.toNat < (c.frame+word i).toNat+8 at h
  let j := x.toNat-(c.frame+word i).toNat
  have eq := congrArg (BitVec.ofNat 64) (Nat.add_sub_of_le h.1)
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.ofNat_toNat] at eq
  exact ⟨⟨j,by unfold j;omega⟩,eq.symm⟩

def Call.lookupWrites (c : Call) (x : Address) := c.nested.Contains x ∨ AtByte (c.frame+72) 8 x

theorem lookupSub {x : Address} (hx : c.lookupWrites x) : c.rest x := by
  rcases hx with n|h
  · exact .inr (.inr (.inr n))
  · exact .inl (tailPart (i:=72) (by decide) (by decide) h)

theorem lookupChanges (e : Boundary c p s) (f : Searched c p s h) :
    Delta p c.lookupWrites (saved c p s) h := by
  intro k hk
  apply f.2
  rintro r hr ⟨x,g,eq⟩
  apply hk x _ eq.symm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · left
    change (c.frame-64#64).toNat ≤ x.toNat ∧ x.toNat < (c.frame-64#64).toNat+64 at g
    change (c.frame-1280#64).toNat ≤ x.toNat ∧ x.toNat < (c.frame-1280#64).toNat+1280
    have bound : 1280 ≤ c.frame.toNat := by have := e.space;unfold Call.frame;bv_omega
    bv_omega
  · right
    exact frameBytes e 72 (by decide) g

theorem savedRest (e : Boundary c p s) :
    Delta p c.rest (spills c p s) (saved c p s) :=
  packet e (Delta.refl _ _ _) 40 (by decide) (by decide) (by decide) 6

theorem lookupRest (e : Boundary c p s) (f : Searched c p s h) :
    Delta p c.rest (spills c p s) h :=
  (savedRest e).chain (lookupChanges e f) (fun _ a => lookupSub a)

theorem connectedRest (e : Boundary c p s) (f : Searched c p s h) :
    Delta p c.rest (spills c p s) (connected c p h) :=
  packet e (lookupRest e f) 48 (by decide) (by decide) (by decide) (conn c.q)

theorem initialReason (e : Boundary c p s) (f : Searched c p s h) :
    loadWord p h (c.frame+40) = 6 := by
  apply Eq.trans _ (latest e (spills c p s) (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40)) 6)
  apply Delta.read e (lookupChanges e f) (fun _ h => restOwned e _ (lookupSub h))
    (fun _ h => .inl (framePart e (i:=40) (by decide) h))
  intro x hx
  rintro (n|hit)
  · exact e.reserved _ (framePart e (i:=40) (by decide) hx) (.inr (.inr n))
  · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
    obtain ⟨⟨k,hk⟩,eq⟩ := hit
    bv_omega

theorem savedState (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ c.q.extent) :
    loadWord p (saved c p s) (c.state+word i) = loadWord p s (c.state+word i) := by
  have st := Delta.set e (spillChange e) (.inl ⟨40,by decide,by decide,rfl⟩ : c.writable (c.frame+40))
    (fun _ g => framePart e (i:=40) (by decide) g) 6
  exact Delta.read e st (fun _ g => .inl g)
    (fun _ a => .inr (.inl (statePart e hi a))) (fun _ a => e.disjoint _ (statePart e hi a))

theorem lookupState (e : Boundary c p s) (f : Searched c p s h)
    (i : Nat) (hi : i+8 ≤ c.q.extent) :
    loadWord p h (c.state+word i) = loadWord p s (c.state+word i) := by
  apply Eq.trans _ (savedState e i hi)
  apply Delta.read e (lookupChanges e f) (fun _ g => restOwned e _ (lookupSub g))
    (fun _ a => .inr (.inl (statePart e hi a)))
  intro x a
  rintro (n|hit)
  · exact e.privateStack _ n (statePart e hi a)
  · exact e.disjoint _ (statePart e hi a) (framePart e (i:=72) (by decide) hit)

theorem beforeAlloc (e : Boundary c p s) (f : Searched c p s h) (nz : peer c.q ≠ 0) :
    loadWord p h (c.state+peer c.q+8) = word c.q.stream.table.owner ∧
    loadWord p h (c.state+1296) = word c.q.stream.table.connections ∧
    loadWord p (connected c p h) (c.state+conn c.q) = c.q.connectionHeader := by
  have hp := (peerRange e.valid nz).2
  have hc := (connRange e.valid nz).2
  have first := lookupState e f ((peer c.q).toNat+8) (by omega)
  have last := lookupState e f (conn c.q).toNat (by omega)
  simp only [word,BitVec.ofNat_add,BitVec.ofNat_toNat,← BitVec.add_assoc] at first last
  refine ⟨first.trans (e.inputs.owner nz),(lookupState e f 1296 (by omega)).trans (e.inputs.connections nz),?_⟩
  apply Eq.trans _ (last.trans (e.inputs.phase nz))
  have here : ∀ x, AtByte (c.state+conn c.q) 8 x → c.stateMem.Contains x := by
    intro x hx
    exact statePart e (i:=(conn c.q).toNat) (by omega) (by simpa [word] using hx)
  exact preserved e (.inl ⟨48,by decide,by decide,rfl⟩ : c.writable (c.frame+48))
    (fun _ a => .inr (.inl (here _ a))) (fun _ a g => e.disjoint _ (here _ a) (framePart e (i:=48) (by decide) g)) _

end Libp2p.OnOpenStream.RISCV64
