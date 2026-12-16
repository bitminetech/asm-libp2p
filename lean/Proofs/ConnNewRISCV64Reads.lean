import Proofs.ConnNewRISCV64Changes
noncomputable section
namespace Libp2p.ConnNew.RISCV64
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
theorem apart (v : Valid q) {i j : Nat} (a : i+8 ≤ j) (z : j+8 ≤ q.heap.extent)
    (p y : Word) (h : AtByte (p+word i) 8 y) : ¬AtByte (p+word j) 8 y := by
  obtain ⟨⟨k,hk⟩,rfl⟩ := h
  rintro ⟨⟨l,hl⟩,eq⟩
  have := v.heap.extent
  change p+word i+word k = p+word j+word l at eq
  unfold word at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_right_inj,←BitVec.ofNat_add,←BitVec.ofNat_add] at eq
  have g := congrArg BitVec.toNat eq
  rw [HeapAlloc.exactWord (by omega),HeapAlloc.exactWord (by omega)] at g
  omega


theorem throughHeap (e : Boundary c p s) (a : Word)
    (state : ∀ x, AtByte a 8 x → c.edits x)
    (away : ∀ i, HeapWord c.q i → ∀ x, AtByte a 8 x → ¬AtByte (c.state+word i) 8 x) :
    loadWord p (buffer c p t) a = loadWord p t a := by
  have here : ∀ x, AtByte a 8 x → c.owned x := fun _ g => .inr (state _ g)
  apply heapKeeps (storeWord p) (fun n => loadWord p n a = loadWord p t a) e.valid
  · exact fun _ i _ h w => (preserved e (stateW w.1) here (away i w) _).trans h
  · exact (preserved e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72)) here (fun _ g h =>
      e.reserved _ (framePart e (i:=72) (by decide) h) (state _ g)) _).trans
      (preserved e (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64)) here (fun _ g h =>
        e.reserved _ (framePart e (i:=64) (by decide) h) (state _ g)) _)

theorem heapValue (e : Boundary c p s) :
    loadWord p (buffer c p t) (c.frame+72) = rx c.q := by
  apply heapKeeps (storeWord p) (fun n => loadWord p n (c.frame+72) = rx c.q) e.valid
  · intro n i x h w
    exact (preserved e (stateW w.1) (fun _ a => .inl (framePart e (i:=72) (by decide) a))
      (fun _ a g => e.disjoint _ (statePart e w.1.2 g) (framePart e (i:=72) (by decide) a)) _).trans h
  · exact latest e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72)) _

theorem heapSlot (e : Boundary c p s) :
    loadWord p (buffer c p (checked c p s)) c.actions = slot c.q := by
  refine (throughHeap e _ (fun _ a => .inr (outputPart e a)) ?_).trans (checkedValue e)
  exact fun i h _ a g => e.separate _ (outputPart e a) (statePart e h.1.2 g)

theorem heapHeader (e : Boundary c p s) (nz : slot c.q ≠ 0) :
    loadWord p (buffer c p (checked c p s)) c.row = header c.q := by
  have row := range e.valid (inside nz)
  have base : c.row = c.state+word (slot c.q).toNat := by simp [Call.row,word]
  have here : ∀ x, AtByte c.row 8 x → c.owned x := fun _ a => .inr (.inl (headerPart e nz a))
  refine (throughHeap e _ (fun _ a => .inl (headerPart e nz a)) ?_).trans ?_
  · intro i w a g h
    rw [base] at g
    rcases w.2 with w1|w1
    · exact apart e.valid (i:=i) (j:=(slot c.q).toNat) (by omega)
        (by simpa using rowFit e.valid nz (i:=0) (by decide)) _ _ h g
    · exact apart e.valid (i:=(slot c.q).toNat) (by omega) w.1.2 _ _ g h
  apply reserveHead (storeWord p) (loadWord p) (setupMem c p s) nz (latest e _ (headerW e nz))
  · intro n i lo hi
    rw [e.valid.layout] at hi
    apply preserved e (rowW e nz (8 * i) (by omega) (by omega)) here
    rw [rowAddress,base]
    exact apart e.valid (by omega) (rowFit e.valid nz (by omega)) _
  · exact fun n => preserved e (outputW c) here
      (fun _ h g => e.separate _ (outputPart e g) (headerPart e nz h)) _

theorem beforeRow (e : Boundary c p s) (nz : slot c.q ≠ 0)
    (i : Nat) (hi : i+8 ≤ 1592) (j : Nat) (al : j%8 = 0) (hj : j+8 ≤ 1680) (x : Word) :
    loadWord p (storeWord p t (c.row+word j) x) (c.state+word i) =
    loadWord p t (c.state+word i) := by
  apply preserved e (rowW e nz j al hj) (fun _ g => .inr (.inl (statePart e (fixed e.valid (by omega)) g)))
  rw [rowAddress]
  have := (range e.valid (inside nz)).1
  exact apart e.valid (by omega) (rowFit e.valid nz hj) _

theorem slotFixed (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 1592) :
    loadWord p (checked c p s) (c.state+word i) = loadWord p s (c.state+word i) := by
  have inner : Delta p c.localMem.Contains s (setupMem c p s) := by
    apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (fun _ a => framePart e (i:=56) (by decide) a)
    apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (fun _ a => framePart e (i:=48) (by decide) a)
    apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (fun _ a => framePart e (i:=40) (by decide) a)
    exact spillChange e
  have first := readFixed e i (by omega) inner
  apply reserveKeeps (storeWord p) (fun n => loadWord p n (c.state+word i) = loadWord p s (c.state+word i))
    _ first _ _ _ e.valid
  · intro nz
    have h := beforeRow (t:=setupMem c p s) e nz i hi 0 rfl (by decide) (header c.q)
    rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at h
    exact h.trans first
  · intro n m j h _ lim
    rw [e.valid.layout] at lim
    exact (beforeRow e n i hi (8 * j) (by omega) (by omega) _).trans h
  · exact fun m h => (preserved e (outputW c)
      (fun _ g => .inr (.inl (statePart e (fixed e.valid (by omega)) g)))
      (fun _ a g => e.separate _ (outputPart e g) (statePart e (fixed e.valid (by omega)) a)) _).trans h

theorem heapFixed (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 1592) :
    loadWord p (buffer c p (checked c p s)) (c.state+word i) = loadWord p s (c.state+word i) := by
  refine (throughHeap e _ (fun _ a => .inl (statePart e (fixed e.valid (by omega)) a)) ?_).trans (slotFixed e i hi)
  intro j w
  have := e.valid.heap.start
  have := w.2
  exact apart e.valid (by omega) w.1.2 _

end Libp2p.ConnNew.RISCV64
