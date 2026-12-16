import Proofs.ScoreDeliveryRISCV64Equal
import Proofs.ScoreInvalidRISCV64Equal
import Proofs.ScoreRejectedRISCV64Counter
import Proofs.ScoreDuplicateRISCV64Ready
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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


variable {P : Address → Prop}

theorem Delta.both (h : Delta p P t u) (a v : Word) :
    Delta p P (storeWord p t a v) (storeWord p u a v) := by
  intro y hy
  have range : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
  simp only [storeWord,patchWord,range,List.foldl_cons,List.foldl_nil,
    VarintLength.RISCV64.patchByte,Std.ExtHashMap.getElem?_insert,h y hy]


theorem Delta.score (h : Delta p P t u) (c : Call) :
    Delta p P (result c p t) (result c p u) := by
  unfold result reference appendPeer ScoreDelivery.reference ScoreDelivery.meshStep ScoreDelivery.firstStep ScoreInvalid.reference
  split
  · apply Delta.both
    intro y hy
    simp only [half,MsPut.RISCV64.writeByte,VarintLength.RISCV64.patchByte,
      Std.ExtHashMap.getElem?_insert,h y hy]
  · split
    · split
      · split
        · apply Delta.both; split
          · exact h
          · exact h.both _ _
        · split
          · exact h
          · exact h.both _ _
      · exact h
    · split
      · split
        · exact h.both _ _
        · exact h
      · exact h

theorem bufferedDelta (v : Word) (e : Boundary c p s) : Delta p c.scratch s (buffered v c p s) := by
  have h : Delta p c.localMem.Contains s (spills c p s) := spillChange e
  have w (i : Nat) (hi : i+8 ≤ 80) := fun x a => framePart e (i:=i) (x:=x) hi a
  exact (((h.set e (ok40 c) (w 40 (by decide)) _).set e (ok48 c) (w 48 (by decide)) _).set e
    (ok56 c) (w 56 (by decide)) _).widen (fun _ g => .inl g)

theorem deliveryOwned (e : Boundary c p s) (v : ScoreDelivery.Valid (delivery c.q))
    (x : Address) (h : (deliveryCall c).owned x) : c.rest x := by
  rcases h with h|⟨a,ok,i,hi,rfl⟩
  · exact .inr (.inr h)
  have inside (k : Nat) (hk : k ≤ 32) :
      c.stateMem.Contains (address (ScoreDelivery.cell c.state (delivery c.q) + word k) i) := by
    rw [ScoreDelivery.cellEq,BitVec.add_assoc]
    unfold address word ScoreDelivery.word
    rw [← BitVec.ofNat_add,address_offset]
    have fits := ScoreDelivery.inside v
    change _ + 32 + 8 ≤ c.q.extent at fits
    apply region_contains_offset _ e.stateValid
    change _ < c.q.extent
    omega
  right; left
  rcases ok with rfl|rfl
  · exact inside 24 (by decide)
  · exact inside 32 (by decide)

theorem invalidOwned (e : Boundary c p s) (v : ScoreInvalid.Valid (reject c.q))
    (x : Address) (h : (invalidCall c).owned x) : c.rest x := by
  obtain ⟨_,i,hi,rfl⟩ := h
  right; left
  change c.stateMem.Contains (ScoreInvalid.cell c.state (reject c.q) + word i)
  rw [ScoreInvalid.cellEq]
  unfold word ScoreInvalid.word
  rw [address_offset]
  have fits := ScoreInvalid.inside v
  change _ + 48 + 8 ≤ c.q.extent at fits
  apply region_contains_offset _ e.stateValid
  change _ < c.q.extent
  omega

end Libp2p.ScoreDuplicate.RISCV64
