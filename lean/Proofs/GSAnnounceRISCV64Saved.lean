import Proofs.GSAnnounceRISCV64Frame
noncomputable section
namespace Libp2p.GSAnnounce.RISCV64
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


open SeenFind (AtByte subrange)

variable {m : Machine} {x : Entry} {xs : List Entry} {a : Word}

structure Saved (c : Call) (p : Mapping) (s m : Machine) : Prop where
  delta : Delta p c.owned s m
  link : loadWord p m c.frame = c.caller
  state : loadWord p m (c.frame+8) = c.state
  request : loadWord p m (c.frame+16) = c.request

theorem apart {p a : Word} {i j : Nat} (hi : i+8 ≤ 128) (hj : j+8 ≤ 128)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (h : AtByte (p+word i) 8 a) : ¬AtByte (p+word j) 8 a := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := h
  rintro ⟨⟨y,hy⟩,eq⟩
  simp only [BitVec.add_assoc,BitVec.add_right_inj,word,← BitVec.ofNat_add] at eq
  have z := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_ofNat] at z
  omega




theorem keepSlot (e : Boundary c p s) {i j : Nat} (hi : i+8 ≤ 128) (hj : j+8 ≤ 128)
    (diff : i+8 ≤ j ∨ j+8 ≤ i) (ok : c.writable (c.frame+word j)) (v : Word) :
    loadWord p (storeWord p m (c.frame+word j) v) (c.frame+word i) =
    loadWord p m (c.frame+word i) :=
  preserved e ok (fun _ h => .inl (framePart e hi h)) (fun _ => apart hi hj diff) v

theorem protectRead (e : Boundary c p s) (d : Delta p c.owned s m)
    (i : Nat) (hi : i+8 ≤ 48) :
    loadWord p m (c.request+word i) = loadWord p s (c.request+word i) := by
  apply mapped_equal
  intro j hj
  apply Delta.outside e d (fun _ h => h)
  refine .inr (.inl ?_)
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.requestValid _ (show i+j < 48 by omega)

theorem ok0 (c : Call) : c.writable (c.frame) := .inl rfl
theorem ok8 (c : Call) : c.writable (c.frame+8) := .inr (.inl rfl)
theorem ok16 (c : Call) : c.writable (c.frame+16) := .inr (.inr (.inl rfl))
theorem ok24 (c : Call) : c.writable (c.frame+24) := .inr (.inr (.inr (.inl rfl)))
theorem ok32 (c : Call) : c.writable (c.frame+32) := .inr (.inr (.inr (.inr (.inl rfl))))
theorem ok48 (c : Call) : c.writable (c.frame+48) := .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
theorem ok88 (c : Call) : c.writable (c.frame+88) := .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
theorem ok96 (c : Call) : c.writable (c.frame+96) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
theorem ok104 (c : Call) : c.writable (c.frame+104) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
theorem ok112 (c : Call) : c.writable (c.frame+112) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
theorem ok120 (c : Call) : c.writable (c.frame+120) := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))))

theorem savedStart (e : Boundary c p s) : Saved c p s (spills c p s) := by
  have d0 := Delta.word e (Delta.refl p c.owned s) (ok0 c) (wordOwned e (ok0 c)) c.caller
  have d1 := Delta.word e d0 (ok8 c) (wordOwned e (ok8 c)) c.state
  have d2 := Delta.word e d1 (ok16 c) (wordOwned e (ok16 c)) c.request
  refine ⟨d2,?_,?_,latest e _ (ok16 c) _⟩
  · have keep (m : Machine) (j : Nat) (lo : 8 ≤ j) (hi : j+8 ≤ 128)
        (ok : c.writable (c.frame+word j)) (v : Word) :
        loadWord p (storeWord p m (c.frame+word j) v) c.frame = loadWord p m c.frame := by
      simpa [word] using keepSlot (m:=m) e (i:=0) (by decide) hi (.inl lo) ok v
    exact (keep _ 16 (by decide) (by decide) (ok16 c) _).trans
      ((keep _ 8 (by decide) (by decide) (ok8 c) _).trans (latest e s (ok0 c) _))
  · exact (keepSlot (i:=8) (j:=16) e (by decide) (by decide) (by decide) (ok16 c) _).trans
      (latest e _ (ok8 c) _)

def preparedRow (c : Call) (p : Mapping) (a : Word) (x : Entry) (xs : List Entry) (m : Machine) :=
  prepare (storeWord p) c.frame a x xs m

theorem savedRow (e : Boundary c p s) (st : Saved c p s m) (a : Word) (x : Entry) (xs : List Entry) :
    let n := checked c p a x xs m
    Saved c p s n ∧ loadWord p n (c.frame+24) = a+184 ∧ loadWord p n (c.frame+32) = word xs.length := by
  have d := st.delta
  have d := Delta.word e d (ok88 c) (wordOwned e (ok88 c)) a
  have d := Delta.word e d (ok24 c) (wordOwned e (ok24 c)) (a+184)
  have d := Delta.word e d (ok32 c) (wordOwned e (ok32 c)) (word xs.length)
  have d := Delta.word e d (ok96 c) (wordOwned e (ok96 c)) x.topic
  have d := Delta.word e d (ok104 c) (wordOwned e (ok104 c)) (GSSendSub.inner x)
  have d := Delta.word e d (ok112 c) (wordOwned e (ok112 c)) (GSSendSub.flag (GSSendSub.wants x))
  have d := Delta.word e d (ok120 c) (wordOwned e (ok120 c)) (GSSendSub.flag (GSSendSub.sends x))
  have d := Delta.word e d (ok48 c) (wordOwned e (ok48 c)) (decision x)
  have keep (i j : Nat) (lo : i+8 ≤ j) (hi : j+8 ≤ 128)
      (ok : c.writable (c.frame+word j)) (t : Machine) (v : Word) :
      loadWord p (storeWord p t (c.frame+word j) v) (c.frame+word i) = loadWord p t (c.frame+word i) :=
    keepSlot e (by omega) hi (.inl lo) ok v
  refine ⟨⟨d,?_,?_,?_⟩,?_,?_⟩
  · simp only [checked,probe,Call.input,prepare]
    have k48 := keep 0 48 (by decide) (by decide) (ok48 c)
    rw [show word 48 = 48 by rfl,show c.frame+word 0 = c.frame from BitVec.add_zero _] at k48
    rw [k48]
    have k120 := keep 0 120 (by decide) (by decide) (ok120 c)
    rw [show word 120 = 120 by rfl,show c.frame+word 0 = c.frame from BitVec.add_zero _] at k120
    rw [k120]
    have k112 := keep 0 112 (by decide) (by decide) (ok112 c)
    rw [show word 112 = 112 by rfl,show c.frame+word 0 = c.frame from BitVec.add_zero _] at k112
    rw [k112]
    have k104 := keep 0 104 (by decide) (by decide) (ok104 c)
    rw [show word 104 = 104 by rfl,show c.frame+word 0 = c.frame from BitVec.add_zero _] at k104
    rw [k104]
    have k96 := keep 0 96 (by decide) (by decide) (ok96 c)
    rw [show word 96 = 96 by rfl,show c.frame+word 0 = c.frame from BitVec.add_zero _] at k96
    rw [k96]
    have k32 := keep 0 32 (by decide) (by decide) (ok32 c)
    rw [show word 32 = 32 by rfl,show c.frame+word 0 = c.frame from BitVec.add_zero _] at k32
    rw [k32]
    have k24 := keep 0 24 (by decide) (by decide) (ok24 c)
    rw [show word 24 = 24 by rfl,show c.frame+word 0 = c.frame from BitVec.add_zero _] at k24
    rw [k24]
    have k88 := keep 0 88 (by decide) (by decide) (ok88 c)
    rw [show word 88 = 88 by rfl,show c.frame+word 0 = c.frame from BitVec.add_zero _] at k88
    rw [k88]
    exact st.link
  · simp only [checked,probe,Call.input,prepare]
    have k48 := keep 8 48 (by decide) (by decide) (ok48 c)
    rw [show word 48 = 48 by rfl,show word 8 = 8 by rfl] at k48
    rw [k48]
    have k120 := keep 8 120 (by decide) (by decide) (ok120 c)
    rw [show word 120 = 120 by rfl,show word 8 = 8 by rfl] at k120
    rw [k120]
    have k112 := keep 8 112 (by decide) (by decide) (ok112 c)
    rw [show word 112 = 112 by rfl,show word 8 = 8 by rfl] at k112
    rw [k112]
    have k104 := keep 8 104 (by decide) (by decide) (ok104 c)
    rw [show word 104 = 104 by rfl,show word 8 = 8 by rfl] at k104
    rw [k104]
    have k96 := keep 8 96 (by decide) (by decide) (ok96 c)
    rw [show word 96 = 96 by rfl,show word 8 = 8 by rfl] at k96
    rw [k96]
    have k32 := keep 8 32 (by decide) (by decide) (ok32 c)
    rw [show word 32 = 32 by rfl,show word 8 = 8 by rfl] at k32
    rw [k32]
    have k24 := keep 8 24 (by decide) (by decide) (ok24 c)
    rw [show word 24 = 24 by rfl,show word 8 = 8 by rfl] at k24
    rw [k24]
    have k88 := keep 8 88 (by decide) (by decide) (ok88 c)
    rw [show word 88 = 88 by rfl,show word 8 = 8 by rfl] at k88
    rw [k88]
    exact st.state
  · simp only [checked,probe,Call.input,prepare]
    have k48 := keep 16 48 (by decide) (by decide) (ok48 c)
    rw [show word 48 = 48 by rfl,show word 16 = 16 by rfl] at k48
    rw [k48]
    have k120 := keep 16 120 (by decide) (by decide) (ok120 c)
    rw [show word 120 = 120 by rfl,show word 16 = 16 by rfl] at k120
    rw [k120]
    have k112 := keep 16 112 (by decide) (by decide) (ok112 c)
    rw [show word 112 = 112 by rfl,show word 16 = 16 by rfl] at k112
    rw [k112]
    have k104 := keep 16 104 (by decide) (by decide) (ok104 c)
    rw [show word 104 = 104 by rfl,show word 16 = 16 by rfl] at k104
    rw [k104]
    have k96 := keep 16 96 (by decide) (by decide) (ok96 c)
    rw [show word 96 = 96 by rfl,show word 16 = 16 by rfl] at k96
    rw [k96]
    have k32 := keep 16 32 (by decide) (by decide) (ok32 c)
    rw [show word 32 = 32 by rfl,show word 16 = 16 by rfl] at k32
    rw [k32]
    have k24 := keep 16 24 (by decide) (by decide) (ok24 c)
    rw [show word 24 = 24 by rfl,show word 16 = 16 by rfl] at k24
    rw [k24]
    have k88 := keep 16 88 (by decide) (by decide) (ok88 c)
    rw [show word 88 = 88 by rfl,show word 16 = 16 by rfl] at k88
    rw [k88]
    exact st.request
  · simp only [checked,probe,Call.input,prepare]
    have k48 := keep 24 48 (by decide) (by decide) (ok48 c)
    rw [show word 48 = 48 by rfl,show word 24 = 24 by rfl] at k48
    rw [k48]
    have k120 := keep 24 120 (by decide) (by decide) (ok120 c)
    rw [show word 120 = 120 by rfl,show word 24 = 24 by rfl] at k120
    rw [k120]
    have k112 := keep 24 112 (by decide) (by decide) (ok112 c)
    rw [show word 112 = 112 by rfl,show word 24 = 24 by rfl] at k112
    rw [k112]
    have k104 := keep 24 104 (by decide) (by decide) (ok104 c)
    rw [show word 104 = 104 by rfl,show word 24 = 24 by rfl] at k104
    rw [k104]
    have k96 := keep 24 96 (by decide) (by decide) (ok96 c)
    rw [show word 96 = 96 by rfl,show word 24 = 24 by rfl] at k96
    rw [k96]
    have k32 := keep 24 32 (by decide) (by decide) (ok32 c)
    rw [show word 32 = 32 by rfl,show word 24 = 24 by rfl] at k32
    rw [k32]
    exact latest e _ (ok24 c) _
  · simp only [checked,probe,Call.input,prepare]
    have k48 := keep 32 48 (by decide) (by decide) (ok48 c)
    rw [show word 48 = 48 by rfl,show word 32 = 32 by rfl] at k48
    rw [k48]
    have k120 := keep 32 120 (by decide) (by decide) (ok120 c)
    rw [show word 120 = 120 by rfl,show word 32 = 32 by rfl] at k120
    rw [k120]
    have k112 := keep 32 112 (by decide) (by decide) (ok112 c)
    rw [show word 112 = 112 by rfl,show word 32 = 32 by rfl] at k112
    rw [k112]
    have k104 := keep 32 104 (by decide) (by decide) (ok104 c)
    rw [show word 104 = 104 by rfl,show word 32 = 32 by rfl] at k104
    rw [k104]
    have k96 := keep 32 96 (by decide) (by decide) (ok96 c)
    rw [show word 96 = 96 by rfl,show word 32 = 32 by rfl] at k96
    rw [k96]
    exact latest e _ (ok32 c) _

end Libp2p.GSAnnounce.RISCV64
