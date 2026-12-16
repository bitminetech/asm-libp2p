import Proofs.PruneToRISCV64Delta
noncomputable section
namespace Libp2p.PruneTo.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def scratch (c : Call) (a : Address) :=
  c.prune.full a ∨ ∃ i, 24 ≤ i ∧ i < 112 ∧ a = address c.frame i

theorem inside (e : Boundary c p s) (x : Address) (h : scratch c x) : c.owned x := by
  rcases h with h|⟨i,_,hi,rfl⟩
  · exact .inr h
  exact .inl (region_contains_offset _ e.frameValid _ hi)

theorem distinct {a : Address} {i j : Nat} (hi : i < 112) (hj : j < 112)
    (h : address a i = address a j) : i = j := by
  unfold address word at h
  have k := congrArg (fun x => (x - a).toNat) h
  dsimp only at k
  rw [BitVec.add_comm a,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.add_sub_cancel,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at k
  exact k

theorem protectedByte (e : Boundary c p s) (i : Nat) (hi : i < 24) :
    ¬scratch c (address c.frame i) := by
  rintro (h|⟨j,hj,lt,same⟩)
  · exact e.reserved _ ⟨⟨i,hi⟩,rfl⟩ h
  have := distinct (by omega) lt same
  omega

theorem savedDelta (e : Boundary c p s) : Delta p c.owned s (spills c p s) := by
  have d := Delta.word e (Delta.refl p c.owned s) (.inl rfl) (wordOwned e (.inl rfl)) c.caller
  exact Delta.word e d (.inr (.inl rfl)) (wordOwned e (.inr (.inl rfl))) c.state

theorem changed (e : Boundary c p s) : Delta p (scratch c) (spills c p s) (converted c p s) := by
  have within (i : Nat) (lo : 24 ≤ i) (hi : i+8 ≤ 112) :
      ∀ j < 8, scratch c (address (address c.frame i) j) := by
    intro j hj
    refine .inr ⟨i+j,by omega,by omega,?_⟩
    exact address_offset _ _ _
  have d := Delta.refl p (scratch c) (spills c p s)
  have d := Delta.word e d (a:=cell c.state c.q+16) (.inr (.inr (.inl rfl))) (fun j hj => Or.inl (.inl (.inl (e.cellData j hj)))) (deadline c.q)
  have d := Delta.word e d (a:=c.frame+72) (.inr (.inr (.inr (.inl rfl)))) (within 72 (by decide) (by decide)) (peerOffset c.q)
  have d := Delta.word e d (a:=c.frame+80) (.inr (.inr (.inr (.inr (.inl rfl))))) (within 80 (by decide) (by decide)) (topicOffset c.q)
  have d := Delta.word e d (a:=c.frame+24) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (within 24 (by decide) (by decide)) (c.q.duration)
  have d := Delta.word e d (a:=c.frame+96) (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))) (within 96 (by decide) (by decide)) (seconds c.q)
  exact d

theorem savedState (e : Boundary c p s) (d : Delta p (scratch c) (spills c p s) t) :
    loadWord p t (c.frame+8) = c.state := by
  refine (Delta.read e d (inside e) ?_ ?_).trans (latest e _ (.inr (.inl rfl)) c.state)
  · rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact wordOwned e (.inr (.inl rfl)) i hi
  · rintro _ ⟨⟨i,hi⟩,rfl⟩
    change ¬scratch c (address (address c.frame 8) i)
    unfold address word
    rw [address_offset]
    exact protectedByte e _ (show 8 + i < 24 by omega)

theorem savedLink (e : Boundary c p s) (d : Delta p (scratch c) (spills c p s) t) :
    loadWord p t c.frame = c.caller := by
  have owned : ∀ x, SeenFind.AtByte c.frame 8 x → c.owned x := by
    rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact wordOwned e (.inl rfl) i hi
  refine (Delta.read e d (inside e) owned ?_).trans
    ((preserved e (.inr (.inl rfl)) owned ?_ c.state).trans (latest e s (.inl rfl) c.caller))
  · rintro _ ⟨⟨i,hi⟩,rfl⟩
    exact protectedByte e i (by omega)
  · rintro _ ⟨⟨i,hi⟩,rfl⟩ ⟨⟨j,hj⟩,same⟩
    change address c.frame i = address (address c.frame 8) j at same
    unfold address word at same
    rw [address_offset] at same
    have := distinct (i:=i) (j:=8+j) (a:=c.frame) (by omega) (by omega) same
    omega

end Libp2p.PruneTo.RISCV64
