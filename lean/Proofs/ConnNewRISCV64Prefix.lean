import Proofs.ConnNewRISCV64Branch
import Proofs.ConnNewRISCV64Stack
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

theorem fixed (v : Valid q) {i : Nat} (hi : i ≤ 1992) : i ≤ q.heap.extent := by
  have := v.heap.start
  unfold HeapAlloc.Request.extent; omega

theorem statePart (e : Boundary c p s) {i : Nat} (h : i+8 ≤ c.q.heap.extent) {x : Address}
    (ha : AtByte (c.state+word i) 8 x) : c.stateMem.Contains x := by
  obtain ⟨⟨j,hj⟩,rfl⟩ := ha
  unfold word
  rw [address_offset]
  exact region_contains_offset _ e.heapValid _ (show i+j < c.q.heap.extent by omega)

theorem readFixed (e : Boundary c p s) (i : Nat) (hi : i+8 ≤ 1992)
    (h : Delta p c.localMem.Contains s t) :
    loadWord p t (c.state+word i) = loadWord p s (c.state+word i) := by
  apply Delta.read e h (fun _ g => .inl g)
    (fun _ g => .inr (.inl (statePart e (fixed e.valid hi) g)))
  exact fun _ g => e.disjoint _ (statePart e (fixed e.valid hi) g)

def prefixPath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame,8)),
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.frame+32,8))]

theorem prefixRun (e : Boundary c p s) :
    ∃ u, SegmentAt c s (prefixPath c) u ∧ Live c p s u 5 ∧ u.mem = (spills c p s).mem ∧
      u.regs.get? .x2 = some c.frame ∧ u.regs.get? .x10 = some c.state ∧
      u.regs.get? .x12 = some c.actions := by
  have pc : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc
  have l0 : Live c p s s 0 := ⟨Stable.refl _ _,e.image,pc⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack := by
    rw [prepare_read (by decide)]; exact e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-80#12) input
  have adjust : c.stack + (-80#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]; rfl
  rw [adjust] at ex
  let m1 := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨first,l1⟩ := l0.writeReg (j := 1) e .x2 c.frame rfl (by decide) rfl ex
  have r0 : Recorded c (event c.base 0) s m1 := first.recorded rfl
  have sp1 : m1.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have val1 : m1.regs.get? .x1 = some c.caller := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact e.returnPtr
  let m2 := storeAdvanced p c.base 1 m1 c.frame c.caller
  obtain ⟨h1,l2⟩ := l1.store (j := 2) (word := c.caller) (ptr := c.frame) (a := c.frame) e
    (.Regidx 1) (.Regidx 2) 0 rfl (.inl (.inl rfl)) (frame_aligned e.stackAligned) (BitVec.add_zero _)
    (read_x2 _ _ (by rw [prepare_read (by decide)]; exact sp1))
    (read_x1 _ _ (by rw [prepare_read (by decide)]; exact val1)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame,8))) m1 m2 := by
    apply h1.recorded
    change event c.base 1 ((m1.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [sp1]; simp
  have ptr2 : m2.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have val2 : m2.regs.get? .x10 = some (c.state) := by
    simp (disch := decide) only [m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  let m3 := storeAdvanced p c.base 2 m2 (c.frame+16) (c.state)
  obtain ⟨h2,l3⟩ := l2.store (j:=3) (word:=c.state) (ptr:=c.frame) (a:=c.frame+16) e
    (.Regidx 10) (.Regidx 2) 16 rfl (.inl (.inr (.inl rfl)) : c.writable (c.frame+16)) (alignWrite e (.inl (.inr (.inl rfl)) : c.writable (c.frame+16))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr2))
    (reg10 _ _ ((prepare_read (by decide)).trans val2)) rfl
  have r2 : Recorded c (event c.base 2 (some (c.frame+16,8))) m2 m3 := by
    apply h2.recorded
    change event c.base 2 ((m2.regs.get? .x2).map (fun y => (y + (16#64),8))) = _
    rw [ptr2]; rfl
  have ptr3 : m3.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have val3 : m3.regs.get? .x11 = some (c.request) := by
    simp (disch := decide) only [m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  let m4 := storeAdvanced p c.base 3 m3 (c.frame+24) (c.request)
  obtain ⟨h3,l4⟩ := l3.store (j:=4) (word:=c.request) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 11) (.Regidx 2) 24 rfl (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24)) (alignWrite e (.inl (.inr (.inr (.inl rfl))) : c.writable (c.frame+24))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr3))
    (reg11 _ _ ((prepare_read (by decide)).trans val3)) rfl
  have r3 : Recorded c (event c.base 3 (some (c.frame+24,8))) m3 m4 := by
    apply h3.recorded
    change event c.base 3 ((m3.regs.get? .x2).map (fun y => (y + (24#64),8))) = _
    rw [ptr3]; rfl
  have ptr4 : m4.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  have val4 : m4.regs.get? .x12 = some (c.actions) := by
    simp (disch := decide) only [m4,m3,m2,m1,advance_other,advance_known,store_other,proceeded,redirected,enterLookup_other,enterHeap_other,e.statePtr,e.requestPtr,e.actionPtr,BitVec.add_zero]
  let m5 := storeAdvanced p c.base 4 m4 (c.frame+32) (c.actions)
  obtain ⟨h4,l5⟩ := l4.store (j:=5) (word:=c.actions) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 12) (.Regidx 2) 32 rfl (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32)) (alignWrite e (.inl (.inr (.inr (.inr (.inl rfl)))) : c.writable (c.frame+32))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr4))
    (reg12 _ _ ((prepare_read (by decide)).trans val4)) rfl
  have r4 : Recorded c (event c.base 4 (some (c.frame+32,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun y => (y + (32#64),8))) = _
    rw [ptr4]; rfl
  refine ⟨m5,r0 (r1 (r2 (r3 (r4 (.done _))))),l5,rfl,?_,?_,?_⟩
  all_goals simp (disch := decide) only [m5,m4,m3,m2,m1,advance_other,store_other,e.statePtr,e.actionPtr,advance_known]


end Libp2p.ConnNew.RISCV64
