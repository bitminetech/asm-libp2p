import Proofs.OnDialRISCV64Row
noncomputable section
namespace Libp2p.OnDial.RISCV64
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
open VarintLength.RISCV64 (patchByte)

def addressed (c : Call) (p : Mapping) (s : Machine) :=
  fields (storeWord p) c.state c.q (allocated c p s)

def tailField (c : Call) (x : Word) :=
  ∃ j : Nat, 24 ≤ j ∧ j+8 ≤ 1680 ∧ AtByte (c.row+word j) 8 x

theorem fieldState (e : Boundary c p s) (nz : offset c.q ≠ 0) {x : Word} (g : tailField c x) :
    c.stateMem.Contains x := by
  obtain ⟨i,_,hi,field⟩ := g
  rw [rowAt] at field
  exact statePart e (rowFit e.valid nz hi) field

theorem idTail (c : Call) (i : Nat) (hi : i < 48) : tailField c (c.row+word i+80) := by
  refine ⟨80 + i,by omega,by omega,⟨0,by decide⟩,?_⟩
  simp [word,BitVec.ofNat_add]
  bv_omega

theorem Delta.byte {P : Address → Prop} {a : Address} (h : Delta p P s t)
    (ha : P a) (v : BitVec 8) : Delta p P s (writeByte p t a v) := by
  intro x hx
  have neq : (p.physical a).toNat ≠ x.toNat :=
    fun eq => hx _ ha (BitVec.eq_of_toNat_eq eq.symm)
  simp only [writeByte,patchByte,Std.ExtHashMap.getElem?_insert,beq_iff_eq,neq,if_false]
  exact h _ hx

theorem fieldChanges (e : Boundary c p s) (nz : offset c.q ≠ 0) :
    Delta p (tailField c) (allocated c p s) (addressed c p s) := by
  have upd {m : Machine} (h : Delta p (tailField c) (allocated c p s) m)
      (j : Nat) (lo : 24 ≤ j) (ha : j%8 = 0) (lim : j+8 ≤ 1680) (v : Word) :
      Delta p (tailField c) (allocated c p s) (storeWord p m (c.row+word j) v) :=
    Delta.set e h (rowW e nz j ha lim) (fun _ g => ⟨j,lo,lim,g⟩) v
  have f0 := upd (Delta.refl _ _ _) 24 (by decide) (by decide) (by decide) c.q.token
  have f1 := upd f0 32 (by decide) (by decide) (by decide) c.q.addr0
  have f2 := upd f1 40 (by decide) (by decide) (by decide) c.q.addr1
  have f3 := upd f2 48 (by decide) (by decide) (by decide) c.q.addr2
  have f4 := upd f3 56 (by decide) (by decide) (by decide) c.q.addr3
  have f5 := upd f4 72 (by decide) (by decide) (by decide) (word c.q.idLen)

  exact f5

theorem configuredChanges (e : Boundary c p s) (nz : offset c.q ≠ 0) :
    Delta p (tailField c) (allocated c p s) (configured c p s) := by
  have loop (k : Nat) (hk : k ≤ 48) (m : Machine)
      (h : Delta p (tailField c) (allocated c p s) m) :
      Delta p (tailField c) (allocated c p s) (copyID (writeByte p) c.state c.q k m) := by
    induction k generalizing m with
    | zero => exact h
    | succ k ih =>
      apply ih (by omega)
      apply h.byte
      rw [show row c.state c.q + 80 + word k = c.row+word k+80 by unfold Call.row; bv_omega]
      exact idTail c k hk
  exact loop _ e.valid.bounded _ (fieldChanges e nz)

theorem configuredRest (e : Boundary c p s) (nz : offset c.q ≠ 0)
    (h : Delta p c.rest (spills c p s) (allocated c p s)) :
    Delta p c.rest (spills c p s) (configured c p s) :=
  h.chain (configuredChanges e nz) (fun _ g => .inr (.inl (fieldState e nz g)))

theorem afterSetup (e : Boundary c p s) (nz : offset c.q ≠ 0) (tcp : c.q.transport = 0)
    (v : Current c p s) :
    loadWord p (configured c p s) c.row = header c.q ∧
    loadWord p (configured c p s) (c.state+1296) = word (OnDial.start c.q) := by
  have ok : ConnNew.quic c.q.allocation = 0 := by
    rw [ConnNew.quic,e.valid.outbound,flags,tcp]; rfl
  have prior := v.2 nz ok
  have lo := (rowBounds e.valid nz).1
  have read (j : Nat) (hj : j ≤ (offset c.q).toNat) :
      loadWord p (configured c p s) (c.state+word j) = loadWord p (allocated c p s) (c.state+word j) := by
    have bound := rowFit e.valid nz (i:=0) (by decide)
    refine Delta.read e (configuredChanges e nz)
      (fun _ g => .inr (.inl (fieldState e nz g)))
      (fun _ g => .inr (.inl (statePart e (by omega) g))) ?_
    rintro x g ⟨i,low,high,t⟩
    rw [rowAt] at t
    exact ConnNew.RISCV64.apart e.valid.allocation (by omega) (rowFit e.valid nz high) _ _ g t
  refine ⟨Eq.trans ?_ prior.1,(read 1296 (by omega)).trans prior.2⟩
  simpa [Call.row,row,word,offset] using read _ (Nat.le_refl _)

end Libp2p.OnDial.RISCV64
