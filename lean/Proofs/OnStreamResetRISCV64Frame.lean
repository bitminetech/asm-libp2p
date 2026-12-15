import Proofs.OnStreamResetRISCV64Recorded
import Requirements.OnStreamResetRISCV64Equal
import Proofs.StreamResetRISCV64Equal
noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open OnStreamClose (inTable hit route header flags kind visible live matchesGeneration app slot record)
open Slot (low32 high32)

theorem frame_aligned (h : c.stack.toNat % 16 = 0) : c.frame.toNat % 8 = 0 := by
  unfold Call.frame; bv_omega

theorem slot_aligned (e : Boundary c p s) : c.slot.toNat % 8 = 0 :=
  aligned_offset _ 8 (frame_aligned e.stackAligned) (by decide)

theorem heapByte (e : Boundary c p s) {x : Nat} (h : HeapFree.Slot c.q.reset.heap x)
    {j : Nat} (hj : j < 8) : c.heap.Contains (address (c.state+word x) j) := by
  change c.heap.Contains (address (address c.state x) j)
  unfold address word StreamReset.word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show x+j < c.q.reset.heap.extent by have := h.2; omega)

theorem sameRead (p : Mapping) (eq : t.mem = u.mem) : loadWord p t = loadWord p u :=
  HeapFree.RISCV64.sameRead p eq

theorem footprintStep (e : Boundary c p s) (f : Footprint c p s t)
    {a : Address} (w : c.writable a) (x : Word) : Footprint c p s (storeWord p t a x) := by
  intro b hb
  refine Eq.trans ?_ (f b hb)
  apply ShellPollSet.RISCV64.patchWord_outside
  intro i hi eq
  exact hb _ (wordOwned e w i hi) (eq.trans (e.contiguous _ w i hi).symm)

theorem scratch (e : Boundary c p s) (t : Machine) {a : Address} (w : c.writable a)
    (inside : ∀ i < 8, c.localMem.Contains (address a i)) (x : Word)
    (i : Nat) (si : HeapFree.Slot c.q.reset.heap i) :
    loadWord p (storeWord p t a x) (c.state+word i) = loadWord p t (c.state+word i) := by
  apply mapped_outside_word
  intro j hj k hk eq
  have same := e.injective _ _ (.inl (heapByte e si hj)) (.inr (inside k hk))
    (eq.trans (e.contiguous _ w k hk).symm)
  exact e.disjoint _ (heapByte e si hj) (same.symm ▸ inside k hk)

theorem earlier (e : Boundary c p s) (t : Machine) {a b : Address} (w : c.writable a)
    (inside : ∀ i < 8, c.localMem.Contains (address b i)) (x : Word)
    (ne : ∀ i < 8, ∀ j < 8, address b i ≠ address a j) :
    loadWord p (storeWord p t a x) b = loadWord p t b := by
  apply mapped_outside_word
  intro i hi j hj eq
  exact ne i hi j hj (e.injective _ _ (.inr (inside _ hi)) (wordOwned e w _ hj)
    (eq.trans (e.contiguous _ w j hj).symm))

theorem written (e : Boundary c p s) (t : Machine) {a : Address} (w : c.writable a) (x : Word) :
    loadWord p (storeWord p t a x) a = x := by
  unfold loadWord storeWord
  exact mapped_saved_word p t a x (e.contiguous _ w)


theorem frameInside (e : Boundary c p s) : ∀ i < 8, c.localMem.Contains (address c.frame i) :=
  fun _ h => frameByte e (by omega)

theorem savedData (e : Boundary c p s) :
    OnStreamClose.DataAt (loadWord p (saved c p s)) c.state c.input c.q.row := by
  have handle : loadWord p (saved c p s) (c.input+16) = loadWord p s (c.input+16) := by
    apply mapped_outside_word
    intro j hj k hk eq
    apply e.apart _ (.inr (frameInside e k hk)) _ (.inr (.inr (.inr (.inl ?_))))
      (eq.trans (e.contiguous c.frame (.inl rfl) k hk).symm)
    change c.arg.Contains (address (address c.input 16) j)
    unfold address word StreamReset.word HeapFree.word
    rw [address_offset]
    exact region_contains_offset _ e.argValid _ (show 16+j < 24 by omega)
  obtain ⟨h,n,b,data⟩ := e.inputs.1
  have same (i : Nat) (a : i%8 = 0) (endI : i+8 ≤ c.q.row.extent) :=
    scratch e s (a:=c.frame) (.inl rfl) (frameInside e) c.caller i ⟨a,by rw [←e.valid.extent];exact endI⟩
  have size := OnStreamClose.header_fits e.valid.table
  refine ⟨handle.trans h,(same 1320 rfl (by omega)).trans n,(same 1312 rfl (by omega)).trans b,?_⟩
  intro inside
  obtain ⟨_,a,lim⟩ := OnStreamClose.slot_bound e.valid.table inside
  obtain ⟨hd,k,f⟩ := data inside
  have field (d : Nat) (al : d%8 = 0) (cap : d ≤ 32) :
      loadWord p (saved c p s) (c.record+word d) = loadWord p s (c.record+word d) := by
    unfold Call.record record word StreamReset.word HeapFree.word
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact same _ (by omega) (by omega)
  exact ⟨(same _ a (by omega)).trans hd,(field 32 rfl (by decide)).trans k,(field 24 rfl (by decide)).trans f⟩


end Libp2p.OnStreamReset.RISCV64
