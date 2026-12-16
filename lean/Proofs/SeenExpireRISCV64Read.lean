import Proofs.SeenExpireRISCV64Delta
noncomputable section
namespace Libp2p.SeenExpire.RISCV64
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


open SeenFind (AtByte)
theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 48) (hj : j+8 ≤ 48)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega


def Saved (c : Call) (p : Mapping) (s t : Machine) := Delta p c.edits (spills c p s) t

theorem spillDelta (e : Boundary c p s) : Delta p c.owned s (spills c p s) := by
  have d0 := Delta.refl p c.owned s
  have w0 : c.writable (c.frame) := .inl (.inl rfl)
  have d1 := Delta.word e d0 w0 (wordOwned e w0) c.caller
  have w1 : c.writable (c.frame+8) := .inl (.inr (.inl rfl))
  have d2 := Delta.word e d1 w1 (wordOwned e w1) c.state
  have w2 : c.writable (c.frame+16) := .inl (.inr (.inr (.inl rfl)))
  have d3 := Delta.word e d2 w2 (wordOwned e w2) c.input
  have w3 : c.writable (c.frame+24) := .inl (.inr (.inr (.inr (.inl rfl))))
  have d4 := Delta.word e d3 w3 (wordOwned e w3) c.table
  have w4 : c.writable (c.frame+32) := .inl (.inr (.inr (.inr (.inr (rfl)))))
  have d5 := Delta.word e d4 w4 (wordOwned e w4) c.count
  exact d5

theorem full (e : Boundary c p s) (st : Saved c p s t) : Delta p c.owned s t :=
  (spillDelta e).chain st (fun _ h => .inr h)

theorem pop0 (e : Boundary c p s) (h : Saved c p s t) :
    loadWord p t (c.frame) = c.caller := by
  have w : c.writable (c.frame) := .inl (.inl rfl)
  have here : ∀ x, AtByte (c.frame) 8 x → c.owned x := by
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    exact wordOwned e w j hj
  refine (Delta.read e h (fun _ z => .inr z) here ?_).trans ?_
  · intro a ha
    apply e.disjoint a
    apply framePart e (i:=0) (by decide)
    simpa [word] using ha
  unfold spills
  refine (preserved e (b:=c.frame+32) (.inl (.inr (.inr (.inr (.inr (rfl)))))) here ?_ c.count).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=0) (j:=32) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (preserved e (b:=c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))) here ?_ c.table).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=0) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (preserved e (b:=c.frame+16) (.inl (.inr (.inr (.inl rfl)))) here ?_ c.input).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=0) (j:=16) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (preserved e (b:=c.frame+8) (.inl (.inr (.inl rfl))) here ?_ c.state).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=0) (j:=8) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact latest e _ w c.caller

theorem pop1 (e : Boundary c p s) (h : Saved c p s t) :
    loadWord p t (c.frame+8) = c.state := by
  have w : c.writable (c.frame+8) := .inl (.inr (.inl rfl))
  have here : ∀ x, AtByte (c.frame+8) 8 x → c.owned x := by
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    exact wordOwned e w j hj
  refine (Delta.read e h (fun _ z => .inr z) here ?_).trans ?_
  · intro a ha
    apply e.disjoint a
    apply framePart e (i:=8) (by decide)
    simpa [word] using ha
  unfold spills
  refine (preserved e (b:=c.frame+32) (.inl (.inr (.inr (.inr (.inr (rfl)))))) here ?_ c.count).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=8) (j:=32) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (preserved e (b:=c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))) here ?_ c.table).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=8) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (preserved e (b:=c.frame+16) (.inl (.inr (.inr (.inl rfl)))) here ?_ c.input).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=8) (j:=16) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact latest e _ w c.state

theorem pop2 (e : Boundary c p s) (h : Saved c p s t) :
    loadWord p t (c.frame+16) = c.input := by
  have w : c.writable (c.frame+16) := .inl (.inr (.inr (.inl rfl)))
  have here : ∀ x, AtByte (c.frame+16) 8 x → c.owned x := by
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    exact wordOwned e w j hj
  refine (Delta.read e h (fun _ z => .inr z) here ?_).trans ?_
  · intro a ha
    apply e.disjoint a
    apply framePart e (i:=16) (by decide)
    simpa [word] using ha
  unfold spills
  refine (preserved e (b:=c.frame+32) (.inl (.inr (.inr (.inr (.inr (rfl)))))) here ?_ c.count).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=16) (j:=32) (by decide) (by decide) (by decide)
    simpa [word] using ha
  refine (preserved e (b:=c.frame+24) (.inl (.inr (.inr (.inr (.inl rfl))))) here ?_ c.table).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=16) (j:=24) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact latest e _ w c.input

theorem pop3 (e : Boundary c p s) (h : Saved c p s t) :
    loadWord p t (c.frame+24) = c.table := by
  have w : c.writable (c.frame+24) := .inl (.inr (.inr (.inr (.inl rfl))))
  have here : ∀ x, AtByte (c.frame+24) 8 x → c.owned x := by
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    exact wordOwned e w j hj
  refine (Delta.read e h (fun _ z => .inr z) here ?_).trans ?_
  · intro a ha
    apply e.disjoint a
    apply framePart e (i:=24) (by decide)
    simpa [word] using ha
  unfold spills
  refine (preserved e (b:=c.frame+32) (.inl (.inr (.inr (.inr (.inr (rfl)))))) here ?_ c.count).trans ?_
  · intro a ha
    apply apart (p:=c.frame) (i:=24) (j:=32) (by decide) (by decide) (by decide)
    simpa [word] using ha
  exact latest e _ w c.table

theorem pop4 (e : Boundary c p s) (h : Saved c p s t) :
    loadWord p t (c.frame+32) = c.count := by
  have w : c.writable (c.frame+32) := .inl (.inr (.inr (.inr (.inr (rfl)))))
  have here : ∀ x, AtByte (c.frame+32) 8 x → c.owned x := by
    rintro _ ⟨⟨j,hj⟩,rfl⟩
    exact wordOwned e w j hj
  refine (Delta.read e h (fun _ z => .inr z) here ?_).trans ?_
  · intro a ha
    apply e.disjoint a
    apply framePart e (i:=32) (by decide)
    simpa [word] using ha
  unfold spills
  exact latest e _ w c.count

end Libp2p.SeenExpire.RISCV64
