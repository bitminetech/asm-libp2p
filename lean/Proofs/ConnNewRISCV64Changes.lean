import Proofs.ConnNewRISCV64Prefix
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

theorem setupRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (setupMem c p s) := by
  apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) : c.writable (c.frame+56)) (fun _ a => .inl (tailPart (i:=56) (by decide) (by decide) a))
  apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+48)) (fun _ a => .inl (tailPart (i:=48) (by decide) (by decide) a))
  apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (fun _ a => .inl (tailPart (i:=40) (by decide) (by decide) a))
  exact Delta.refl _ _ _

theorem stateW {i : Nat} (h : HeapAlloc.Slot c.q.heap i) : c.writable (c.state+word i) :=
  .inr (.inr ⟨i,h,rfl⟩)
theorem outputW (c : Call) : c.writable c.actions := .inr (.inl rfl)
theorem outputPart (e : Boundary c p s) {x : Word} (h : AtByte c.actions 8 x) :
    c.actionMem.Contains x := by
  obtain ⟨⟨i,hi⟩,rfl⟩ := h
  exact region_contains_offset _ e.actionValid _ hi

theorem rowAligned (v : Valid q) (nz : slot q ≠ 0) : (slot q).toNat % 8 = 0 := by
  obtain ⟨i,hi,eq⟩ := inside nz
  rw [eq,AllocSlot.atIndex,stride v]
  have ok := v.table.2.1
  have bound := v.storage
  unfold AllocSlot.extent at bound
  rw [stride v] at bound
  have lim := v.heap.extent
  unfold HeapAlloc.Request.extent at lim
  rw [HeapAlloc.exactWord (by omega)]
  omega

theorem rowFit (v : Valid q) (nz : slot q ≠ 0) {i : Nat} (lim : i+8 ≤ 1680) :
    (slot q).toNat + i + 8 ≤ q.heap.extent := by
  have := (range v (inside nz)).2
  unfold HeapAlloc.Request.extent; omega

theorem rowAddress (c : Call) (i : Nat) :
    c.row+word i = c.state+word ((slot c.q).toNat + i) := by
  simp [Call.row,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem rowPart (e : Boundary c p s) (nz : slot c.q ≠ 0) (i : Nat) (lim : i+8 ≤ 1680)
    {a : Word} (h : AtByte (c.row+word i) 8 a) : c.stateMem.Contains a := by
  rw [rowAddress] at h
  exact statePart e (rowFit e.valid nz lim) h

theorem rowW (e : Boundary c p s) (nz : slot c.q ≠ 0) (i : Nat)
    (ha : i%8 = 0) (hi : i+8 ≤ 1680) : c.writable (c.row+word i) := by
  rw [rowAddress]
  have := rowAligned e.valid nz
  exact stateW ⟨by omega,rowFit e.valid nz hi⟩

theorem headerW (e : Boundary c p s) (nz : slot c.q ≠ 0) : c.writable c.row := by
  simpa [word] using rowW e nz 0 rfl (by decide)
theorem headerPart (e : Boundary c p s) (nz : slot c.q ≠ 0)
    {a : Word} (h : AtByte c.row 8 a) : c.stateMem.Contains a :=
  rowPart e nz 0 (by decide) (by simpa [word] using h)

theorem slotRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (checked c p s) := by
  apply reserveKeeps (storeWord p) (Delta p c.rest (spills c p s)) _ (setupRest e) _ _ _ e.valid
  · intro nz
    exact Delta.set e (setupRest e) (headerW e nz) (fun _ h => .inr (.inl (headerPart e nz h))) _
  · intro nz m i h _ hi
    rw [e.valid.layout] at hi
    exact Delta.set e h (rowW e nz (8 * i) (by omega) (by omega))
      (fun _ a => .inr (.inl (rowPart e nz _ (by omega) a))) _
  · exact fun _ h => Delta.set e h (outputW c) (fun _ a => .inr (.inr (outputPart e a))) _

theorem heapRest (e : Boundary c p s) :
    Delta p c.rest (spills c p s) (buffer c p (checked c p s)) := by
  apply heapKeeps (storeWord p) (Delta p c.rest (spills c p s)) e.valid
  · exact fun _ i _ h w => Delta.set e h (stateW w.1)
      (fun _ a => .inr (.inl (statePart e w.1.2 a))) _
  · apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))) : c.writable (c.frame+72)) (fun _ a => .inl (tailPart (i:=72) (by decide) (by decide) a))
    apply Delta.set e _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) : c.writable (c.frame+64)) (fun _ a => .inl (tailPart (i:=64) (by decide) (by decide) a))
    exact slotRest e

theorem readArg (e : Boundary c p s) (h : Delta p c.rest (spills c p s) t)
    (i : Nat) (hi : i+8 ≤ 16) :
    loadWord p t (c.request+word i) = loadWord p s (c.request+word i) := by
  apply mapped_equal
  intro j hj
  apply Delta.outside e (ownedChange e h) (fun _ a => a)
  apply Or.inr; apply Or.inl
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.requestValid _ (show i+j < 16 by omega)

theorem checkedValue (e : Boundary c p s) : loadWord p (checked c p s) c.actions = slot c.q :=
  reserveOut (storeWord p) (loadWord p) (fun m => latest e m (outputW c)) _

end Libp2p.ConnNew.RISCV64
