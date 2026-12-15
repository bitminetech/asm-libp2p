import Proofs.MuxRstRISCV64Boundary
import Proofs.StreamResetRISCV64Recorded
import Requirements.StreamResetRISCV64Equal
import Proofs.HeapFreeRISCV64Equal

noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem frame_aligned (h : c.stack.toNat % 16 = 0) : c.frame.toNat % 8 = 0 := by
  unfold Call.frame; bv_omega

theorem slot_aligned (e : Boundary c p s) : c.slot.toNat % 8 = 0 :=
  aligned_offset _ 16 (frame_aligned e.stackAligned) (by decide)

theorem heapByte (e : Boundary c p s) {x : Nat} (h : HeapFree.Slot c.q.heap x)
    {j : Nat} (hj : j < 8) : c.heap.Contains (address (c.state+word x) j) := by
  change c.heap.Contains (address (address c.state x) j)
  unfold address word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show x+j < c.q.heap.extent by have := h.2; omega)

theorem frameByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.localMem.Contains (address c.frame i) :=
  region_contains_offset _ e.frameValid _ (show i < 32 by omega)

theorem slotByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.localMem.Contains (address c.slot i) := by
  change c.localMem.Contains (address (address c.frame 16) i)
  unfold address word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (show 16 + i < 32 by omega)


theorem ptrByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.localMem.Contains (address (c.frame+8) i) := by
  change c.localMem.Contains (address (address c.frame 8) i)
  unfold address word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (show 8 + i < 32 by omega)

theorem savedByte (e : Boundary c p s) {i : Nat} (h : i < 8) :
    c.localMem.Contains (address (c.frame+24) i) := by
  change c.localMem.Contains (address (address c.frame 24) i)
  unfold address word HeapFree.word
  rw [address_offset]
  exact region_contains_offset _ e.frameValid _ (show 24 + i < 32 by omega)

theorem stateWrite {i : Nat} (si : HeapFree.Slot c.q.heap i) : c.writable (c.state+word i) :=
  .inr (.inr (.inr (.inr ⟨i,si,rfl⟩)))

theorem laws (e : Boundary c p s) : Laws c.q c.state (loadWord p) (storeWord p) := by
  constructor
  · intro m i j x si sj ne
    apply mapped_outside_word
    intro y hy z hz eq
    exact HeapFree.apartWords e.valid.heap si sj ne c.state hz hy
      (e.injective _ _ (.inl (heapByte e si hz)) (.inl (heapByte e sj hy))
        ((e.contiguous _ (stateWrite si) z hz).trans eq.symm))
  intro m i x si
  exact mapped_saved_word p m _ x (e.contiguous _ (stateWrite si))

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
    (i : Nat) (si : HeapFree.Slot c.q.heap i) :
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

theorem preparedFrame (e : Boundary c p s) :
    AtHead c.q c.state c.q.nodes (loadWord p (initialFrame c p s)) ∧ Footprint c p s (initialFrame c p s) ∧
    loadWord p (initialFrame c p s) c.frame = c.caller ∧ loadWord p (initialFrame c p s) (c.frame+8) = c.state := by
  unfold initialFrame
  have w : c.writable (c.frame+8) := .inr (.inr (.inl rfl))
  refine ⟨AtHead.transfer (load:=loadWord p s) e.valid ⟨e.valid.members,e.inputs.2.2.1,e.inputs.2.1,e.inputs.2.2.2⟩ ?_,
    footprintStep e (footprintStep e (t:=s) (a:=c.frame) (fun _ _ => rfl) (.inl rfl) c.caller) w c.state,?_,
    written e (storeWord p s c.frame c.caller) w c.state⟩
  · intro i hi
    exact (scratch e (storeWord p s c.frame c.caller) w (fun _ h => ptrByte e h) c.state i hi).trans
      (scratch e s (a:=c.frame) (.inl rfl) (fun _ h => frameByte e h) c.caller i hi)
  refine (earlier e (storeWord p s c.frame c.caller) (b:=c.frame) w (fun _ h => frameByte e h) c.state ?_).trans
    (written e s (a:=c.frame) (.inl rfl) c.caller)
  intro i hi j hj
  unfold address word HeapFree.word
  bv_omega

theorem initial (e : Boundary c p s) :
    AtHead c.q c.state c.q.nodes (loadWord p (spills c p s)) ∧ Footprint c p s (spills c p s) ∧
    loadWord p (spills c p s) c.frame = c.caller ∧ loadWord p (spills c p s) (c.frame+8) = c.state ∧
    loadWord p (spills c p s) (c.frame+24) = c.record := by
  obtain ⟨a,b,l,r⟩ := preparedFrame e
  have w : c.writable (c.frame+24) := .inr (.inr (.inr (.inl rfl)))
  exact ⟨a.transfer e.valid (scratch e (initialFrame c p s) w (fun _ h => savedByte e h) c.record),
    footprintStep e b w c.record,
    (earlier e (initialFrame c p s) (b:=c.frame) w (fun _ h => frameByte e h) c.record
      (by intro i hi j hj; unfold address word HeapFree.word; bv_omega)).trans l,
    (earlier e (initialFrame c p s) (b:=c.frame+8) w (fun _ h => ptrByte e h) c.record
      (by intro i hi j hj; unfold address word HeapFree.word; bv_omega)).trans r,
    written e (initialFrame c p s) w c.record⟩

def saved (c : Call) (p : Mapping) (t : Machine) (h : Node) (xs : List Node) :=
  marshal c p (storeWord p t (c.record+88) (head xs)) h.offset

structure ReadyAt (c : Call) (p : Mapping) (s t : Machine) (xs : List Node) : Prop where
  live : Live c p s t 6
  stream : t.regs.get? .x12 = some c.record
  state : t.regs.get? .x10 = some c.state
  stack : t.regs.get? .x2 = some c.frame
  atHead : AtHead c.q c.state xs (loadWord p t)
  outside : Footprint c p s t
  link : loadWord p t c.frame = c.caller
  ptr : loadWord p t (c.frame+8) = c.state
  stored : loadWord p t (c.frame+24) = c.record

end Libp2p.StreamReset.RISCV64
