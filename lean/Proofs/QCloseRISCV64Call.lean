import Proofs.QCloseRISCV64Memory
import Proofs.QEventRISCV64Equal

namespace Libp2p.QClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
attribute [local irreducible] VarintLength.RISCV64.patchWord
set_option linter.unusedSimpArgs false

private theorem not_leaf {r : Register} (kept : volatile r = false) :
    QEvent.RISCV64.volatile r = false := by
  cases r <;> simp_all [volatile, QEvent.RISCV64.volatile]

theorem fromLeaf {p : Mapping} {s t : Machine} (stable : QEvent.RISCV64.Stable p s t) :
    Stable p s t :=
  ⟨fun _ h => stable.1.registers _ (not_leaf h), stable.1.tags, stable.1.effects,
    stable.1.cycles, stable.1.choices, stable.2⟩

private theorem slot_valid {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (i n : Nat) (ok : i+n ≤ 48) : (⟨c.slot i, n⟩ : Region).Valid := by
  have span : c.frame.Valid := e.frameValid
  change c.frameBase.toNat + 48 ≤ 2^64 at span
  change (c.frameBase + BitVec.ofNat 64 i).toNat + n ≤ 2^64
  have small : i < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mod_le _ _) _) (by omega)

theorem branch_resume (base : Address) : sequential base 11 = resume base := by
  change base + 26#64 + 4#64 = base + 30#64
  rw [BitVec.add_assoc]; rfl

theorem resume_even {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    Sail.BitVec.access c.offer.stop 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  change (sequential c.base 11).toNat % 2 = 0
  rw [branch_resume]
  change (c.base + 30#64).toNat % 2 = 0
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),
    Nat.add_mod, e.textEven]
  rfl

theorem resume_outside {base : Address} {x : QEvent.RISCV64.Site}
    (found : x ∈ QEvent.RISCV64.sites) : callee base + BitVec.ofNat 64 x.offset ≠ sequential base 11 := by
  intro eq
  rw [branch_resume] at eq
  have diff : resume base = callee base + 94#64 := by
    change base + 30#64 = base - 64#64 + 94#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [diff] at eq
  have exactOffset := congrArg BitVec.toNat ((BitVec.add_right_inj (callee base)).mp eq)
  have fit : ∀ row ∈ QEvent.RISCV64.sites, row.offset < 94 := by decide +kernel
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (fit _ found) (by decide : 94 < 2^64))] at exactOffset
  have := fit _ found
  omega

private theorem offerRead {c : Call} {a : Address} {n : Nat}
    (access : QEvent.RISCV64.Readable c.offer a n) : n = 8 ∧ c.readable a := by
  cases access with
  | kind => exact ⟨rfl, slot_read c 1⟩
  | size =>
    refine ⟨rfl, ?_⟩
    have eq : c.offer.input + 8#64 = c.slot 16 := span_slot c 8 8
    change c.readable (c.offer.input + 8#64)
    rw [eq]; exact slot_read c 2
  | extent => exact ⟨rfl, .inr (.inr (.inl rfl))⟩
  | count => exact ⟨rfl, .inr (.inr (.inr rfl))⟩

theorem offerWritable {c : Call} {a : Address}
    (fits : c.request.fits) (access : QEvent.RISCV64.Writable c.offer a) :
    c.writable a := by
  cases access with
  | count => exact .inr ⟨fits, .inl rfl⟩
  | last =>
    refine .inr ⟨fits, .inr ⟨3, ?_⟩⟩
    change c.queue ((reservation c.request).last) = _
    rw [reservation_last]; rfl
  | size => exact .inr ⟨fits, .inr ⟨0, by simp [QEvent.RISCV64.Call.atState, Call.offer, Call.queue]⟩⟩
  | kind => exact .inr ⟨fits, .inr ⟨1, rfl⟩⟩
  | output => exact slot_permitted c 3

private theorem queue_byte {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (i : Nat) (hi : i < c.request.header.size.toNat) :
    c.state.Contains (c.queue i) := region_contains_offset _ e.stateValid i hi

private theorem text_byte {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (i : Nat) (hi : i < QEvent.RISCV64.executableExtent) :
    c.leafText.Contains (callee c.base + BitVec.ofNat 64 i) := region_contains_offset _ e.leafValid i hi

private theorem resume_byte {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (i : Nat) (hi : i < 2) : c.text.Contains (c.offer.stop + BitVec.ofNat 64 i) :=
  have span := code_span c.base e.textValid 30 2 (by decide)
  have addr : c.offer.stop = c.base + 30#64 := branch_resume c.base
  addr ▸ span i hi

theorem leaf_entry {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (ready : CallReady c p s t) : QEvent.RISCV64.Entry c.offer p t := by
  have frameAligned := frame_aligned e.stackAligned e.stackFits
  have enoughHeader : 24 ≤ c.request.header.size.toNat := by
    have v := e.layout.2.1
    change 24 + _ ≤ _ at v
    omega
  have stable {f : Machine} (h : QEvent.RISCV64.Stable p t f) : Stable p s f :=
    ready.stable.trans (fromLeaf h)
  have leafPC : t.regs.get? .PC = some (QEvent.RISCV64.sitePC c.offer.base 0) := by
    change t.regs.get? .PC = some (callee c.base + 0#64)
    rw [BitVec.add_zero]; exact ready.pc
  refine ⟨?_, ready.loaded.leaf, e.resumeExecutable, leafPC, ready.state, ?_, ready.link⟩
  · refine {
      layout := reservation_layout _ e.layout, codeValid := e.leafValid, stateValid := e.stateValid,
      inputValid := slot_valid e 8 16 (by decide), outputValid := slot_valid e 24 8 (by decide),
      stateReadable := e.stateReadable, inputReadable := ?_, initialState := ready.state,
      initialInput := ready.input, initialOutput := ready.out, kindWord := requestKind e ready,
      sizeWord := ?_, extentWord := ?_, countWord := ?_, even := e.leafEven,
      returnEven := resume_even e, returnOutside := ?_, stateAligned := e.stateAligned,
      inputAligned := stack_slot c 8 (by decide) frameAligned,
      outputAligned := stack_slot c 24 (by decide) frameAligned,
      profile := ?_, fetch := ?_, read := ?_, readUnmasked := ?_, dataProfile := ?_,
      write := ?_, contiguous := ?_, ordinary := ?_, separateStateCode := ?_,
      separateStateInput := ?_, separateStateReturn := ?_, separateOutputCode := ?_,
      separateOutputState := ?_, separateOutputInput := ?_, separateOutputReturn := ?_ }
    · intro i hi
      change p.readable (c.slot 8 + BitVec.ofNat 64 i)
      rw [span_slot]
      exact e.stackReadable _ (by omega)
    · have eq : c.offer.input + 8#64 = c.slot 16 := span_slot c 8 8
      change mappedBytes (p.view t) (c.offer.input + 8#64) 8 = _
      rw [eq]
      exact requestSize e ready
    · exact (word_mem ready.memory).trans ((state_after_stack e 0 (by omega)).trans e.sizeWord)
    · exact (word_mem ready.memory).trans ((state_after_stack e 16 (by omega)).trans e.countWord)
    · intro site member
      exact resume_outside member
    · intro f change
      have profile := e.profile f (stable change)
      exact ⟨profile.compressed, profile.noLandingPads⟩
    · intro f change a n hn span
      exact e.fetch f (stable change) a n hn (.inr span)
    · intro f change a n access
      obtain ⟨rfl, readable⟩ := offerRead access
      exact e.read f (stable change) a readable
    · intro f change a n access
      exact e.unmasked f (stable change) a (offerRead access).2
    · intro f change
      exact e.dataProfile f (stable change)
    · intro f change a yes access
      exact e.write f (stable change) a (offerWritable ((reservation_fits _ e.layout).mp yes) access)
    · intro a yes access
      exact e.contiguous a (offerWritable ((reservation_fits _ e.layout).mp yes) access)
    · intro a yes access
      exact e.ordinary a (offerWritable ((reservation_fits _ e.layout).mp yes) access)
    · intro i hi j hj eq
      exact e.stateLeaf _ (queue_byte e j hj) _ (text_byte e i hi) eq.symm
    · intro i hi j hj
      exact e.frameState _ (slotSpan e.frameValid 8 (by decide) i hi) _ (queue_byte e j hj)
    · intro i hi j hj eq
      exact e.stateText _ (queue_byte e j hj) _ (resume_byte e i hi) eq.symm
    · intro i hi j hj eq
      have atOut := e.contiguous (c.slot 24) (slot_permitted c 3) j hj
      change p.physical (c.slot 24 + BitVec.ofNat 64 j) = _ at atOut
      change _ = p.physical (c.slot 24) + BitVec.ofNat 64 j at eq
      rw [← atOut] at eq
      exact e.frameLeaf _ (slotSpan e.frameValid 24 (by decide) j hj) _ (text_byte e i hi) eq.symm
    · intro i hi j hj eq
      have atOut := e.contiguous (c.slot 24) (slot_permitted c 3) j hj
      change p.physical (c.slot 24 + BitVec.ofNat 64 j) = _ at atOut
      change _ = p.physical (c.slot 24) + BitVec.ofNat 64 j at eq
      rw [← atOut] at eq
      exact e.frameState _ (slotSpan e.frameValid 24 (by decide) j hj) _ (queue_byte e i hi) eq.symm
    · intro i hi j hj eq
      have atOut := e.contiguous (c.slot 24) (slot_permitted c 3) j hj
      change p.physical (c.slot 24 + BitVec.ofNat 64 j) = _ at atOut
      change _ = p.physical (c.slot 24) + BitVec.ofNat 64 j at eq
      rw [← atOut] at eq
      have h := e.injectiveFrame _ _
        (slotSpan e.frameValid 8 (by decide) i hi) (slotSpan e.frameValid 24 (by decide) j hj)
      apply h _ eq
      rw [span_slot, span_slot]
      intro same
      have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj c.frameBase).mp same)
      have smallLeft : 8 + i < 2 ^ 64 := by omega
      have smallRight : 24 + j < 2 ^ 64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallLeft, Nat.mod_eq_of_lt smallRight] at offsets
      omega
    · intro i hi j hj eq
      have atOut := e.contiguous (c.slot 24) (slot_permitted c 3) j hj
      change p.physical (c.slot 24 + BitVec.ofNat 64 j) = _ at atOut
      change _ = p.physical (c.slot 24) + BitVec.ofNat 64 j at eq
      rw [← atOut] at eq
      exact e.frameText _ (slotSpan e.frameValid 24 (by decide) j hj) _ (resume_byte e i hi) eq.symm
  · refine ⟨c.frameBase, ready.sp, ?_⟩
    change (c.stack - 48#64).toNat % 16 = 0
    have fit := e.stackFits
    have le : (48#64) ≤ c.stack := fit
    rw [BitVec.toNat_sub_of_le le]
    have align := e.stackAligned
    change (c.stack.toNat - 48) % 16 = 0
    omega

theorem leaf_safe {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {a : Address} (h : PeerSafe c p a) : QEvent.RISCV64.PeerSafe c.offer p a := by
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact h.2 c.leafText (by simp [Call.regions]) _ (text_byte e i hi)
  · intro i hi
    change a ≠ p.physical (c.slot 24) + BitVec.ofNat 64 i
    rw [← e.contiguous (c.slot 24) (slot_permitted c 3) i hi]
    exact (h.2 c.frame (by simp [Call.regions]) _ (slotSpan e.frameValid 24 (by decide) i hi)).symm
  · intro i hi
    exact h.2 c.text (by simp [Call.regions]) _ (resume_byte e i hi)
  · intro i hi
    exact h.2 c.state (by simp [Call.regions]) _ (queue_byte e i hi)
  · intro i hi
    exact h.2 c.frame (by simp [Call.regions]) _ (slotSpan e.frameValid 8 (by decide) i hi)

theorem embed_leaf {c : Call} {p : Mapping} {s t u : Machine} {es : List Observation}
    (e : Entry c p s) (nested : QEvent.RISCV64.ClosedExecution c.offer.base c.offer.stop
      (QEvent.RISCV64.PeerSafe c.offer p) t es u) :
    ClosedRun c p t es u := by
  induction nested with
  | done mid _ => exact .done mid
  | next one _ ih =>
    exact .next (fun writes safe => .callee (one writes (fun w mem => leaf_safe e (safe w mem)))) ih

def reserved (c : Call) (p : Mapping) (s : Machine) : Machine :=
  QEvent.RISCV64.resultState c.offer p (stackWrites c p s)

def offerStores (c : Call) : List (Address × Address) :=
  [(c.queue 16, BitVec.ofNat 64 (reservation c.request).newCount),
   (c.queue ((reservation c.request).offset + 24), 0),
   (c.queue (reservation c.request).offset, BitVec.ofNat 64 size),
   (c.queue ((reservation c.request).offset + 8), kind),
   (c.slot 24, BitVec.ofNat 64 (reservation c.request).offset)]

def patchAt (p : Mapping) (m : Machine) (a : Address × Address) : Machine :=
  patchWord m (p.physical a.1) a.2

theorem reserved_yes {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (yes : c.request.fits) : reserved c p s = (offerStores c).foldl (patchAt p) (stackWrites c p s) := by
  unfold reserved
  simp only [QEvent.RISCV64.resultState, QEvent.reference, Call.offer,
    if_pos ((reservation_fits _ e.layout).mpr yes)]
  simp only [offerStores, List.foldl_cons, List.foldl_nil, patchAt]
  rfl

theorem reserved_no {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (no : ¬ c.request.fits) : reserved c p s = stackWrites c p s := by
  unfold reserved
  simp [QEvent.RISCV64.resultState, QEvent.reference, Call.offer, reservation_fits _ e.layout, no]

private theorem fold_mem (p : Mapping) (stores : List (Address × Address)) {s t : Machine}
    (same : s.mem = t.mem) : (stores.foldl (patchAt p) s).mem = (stores.foldl (patchAt p) t).mem := by
  induction stores generalizing s t with
  | nil => exact same
  | cons w rest ih =>
    exact ih (VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ same)

theorem leaf_memory {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s) (ready : CallReady c p s t) :
    (QEvent.RISCV64.resultState c.offer p t).mem = (reserved c p s).mem := by
  by_cases fits : c.request.fits
  · rw [reserved_yes e fits]
    have eq : QEvent.RISCV64.resultState c.offer p t = (offerStores c).foldl (patchAt p) t := by
      simp only [QEvent.RISCV64.resultState, QEvent.reference, Call.offer,
        if_pos ((reservation_fits _ e.layout).mpr fits)]
      simp only [offerStores, List.foldl_cons, List.foldl_nil, patchAt]
      rfl
    rw [eq]; exact fold_mem p _ ready.memory
  · rw [reserved_no e fits]
    simpa [QEvent.RISCV64.resultState, QEvent.reference, Call.offer, reservation_fits _ e.layout, fits]
      using ready.memory

theorem store_member {c : Call} (yes : c.request.fits) {a : Address × Address}
    (inside : a ∈ offerStores c) : c.writable a.1 := by
  simp only [offerStores, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl
  · exact .inr ⟨yes, .inl rfl⟩
  · exact .inr ⟨yes, .inr ⟨3, rfl⟩⟩
  · exact .inr ⟨yes, .inr ⟨0, by simp⟩⟩
  · exact .inr ⟨yes, .inr ⟨1, rfl⟩⟩
  · exact slot_permitted c 3

private theorem fold_loaded {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (stores : List (Address × Address)) {t : Machine} (before : Loaded c p t)
    (allowed : ∀ a ∈ stores, c.writable a.1) : Loaded c p (stores.foldl (patchAt p) t) := by
  induction stores generalizing t with
  | nil => exact before
  | cons a rest ih =>
    exact ih (e.patchLoaded before (allowed _ List.mem_cons_self) a.2)
      (fun w mem => allowed w (List.mem_cons_of_mem _ mem))

theorem leaf_loaded {c : Call} {p : Mapping} {s t u : Machine} (e : Entry c p s)
    (ready : CallReady c p s t) (memory : u.mem = (QEvent.RISCV64.resultState c.offer p t).mem) :
    Loaded c p u := by
  by_cases yes : c.request.fits
  · have eq : QEvent.RISCV64.resultState c.offer p t = (offerStores c).foldl (patchAt p) t := by
      simp only [QEvent.RISCV64.resultState, QEvent.reference, Call.offer,
        if_pos ((reservation_fits _ e.layout).mpr yes)]
      simp only [offerStores, List.foldl_cons, List.foldl_nil, patchAt]
      rfl
    rw [eq] at memory
    have loaded := fold_loaded e (offerStores c) ready.loaded (fun a mem => store_member yes mem)
    exact Loaded.memory (s := (offerStores c).foldl (patchAt p) t) (t := u) loaded memory
  · have eq : QEvent.RISCV64.resultState c.offer p t = t := by
      simp [QEvent.RISCV64.resultState, QEvent.reference, Call.offer, reservation_fits _ e.layout, yes]
    rw [eq] at memory
    exact Loaded.memory (s := t) (t := u) ready.loaded memory

structure LeafReturned (c : Call) (p : Mapping) (s t u : Machine) : Prop where
  nested : ClosedRun c p t (QEvent.RISCV64.trace c.offer) u
  resumeSite : AtSite c p s u 12
  status : u.regs.get? .x10 = some (QClose.status c.request)
  sp : u.regs.get? .x2 = some c.frameBase
  memory : u.mem = (reserved c p s).mem

theorem leaf_run {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (ready : CallReady c p s t) : ∃ u, LeafReturned c p s t u := by
  have enter := leaf_entry e ready
  obtain ⟨u, executed, stable, status, memory⟩ :=
    QEvent.RISCV64.closed_refinement enter.boundary enter.loaded enter.pc enter.link
  obtain ⟨theoremFinal, _, returned, uniquely⟩ :=
    QEvent.RISCV64.equal.termination c.offer p t enter
  have eq : u = theoremFinal := (uniquely _ _ executed.serial).1
  have resumed : u.regs.get? .PC = some (sitePC c.base 12) := by
    rw [eq]
    exact returned.trans (congrArg some (next_pc _ 11 12 rfl))
  have keepSP : u.regs.get? .x2 = some c.frameBase :=
    (stable.1.registers .x2 rfl).trans ready.sp
  exact ⟨u, embed_leaf e executed, ⟨ready.stable.trans (fromLeaf stable), leaf_loaded e ready memory, resumed⟩,
    by simpa [QEvent.status, QClose.status, Call.offer, reservation_fits _ e.layout] using status,
    keepSP, memory.trans (leaf_memory e ready)⟩

theorem kept_spill {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (i : Fin 6) (separate : i ≠ 3) :
    mappedBytes (p.view (reserved c p s)) (c.slot ((8 : Nat) * i.val)) 8 =
      mappedBytes (p.view (stackWrites c p s)) (c.slot ((8 : Nat) * i.val)) 8 := by
  by_cases yes : c.request.fits
  · rw [reserved_yes e yes]
    have keep (off : Nat) (v : Address) (ok : c.writable (c.queue off))
        (bounds : Span c.state (c.queue off) 8) (m : Machine) :
        mappedBytes (p.view (patchWord m (p.physical (c.queue off)) v)) (c.slot ((8 : Nat) * i.val)) 8 =
          mappedBytes (p.view m) (c.slot ((8 : Nat) * i.val)) 8 := by
      apply e.unchanged ok
      intro x hx y hy
      exact e.frameState _ (slotSpan e.frameValid _ (by have := i.isLt; omega) x hx) _ (bounds y hy)
    have count : c.recordWord (c.queue 16) := ⟨yes, .inl rfl⟩
    have cell (j : Fin 4) : c.recordWord (c.queue ((reservation c.request).offset + (8 : Nat) * j.val)) :=
      ⟨yes, .inr ⟨j, rfl⟩⟩
    have cell0 : c.recordWord (c.queue (reservation c.request).offset) := by
      simpa using cell 0
    let m0 := stackWrites c p s
    let m1 := patchWord m0 (p.physical (c.queue 16)) (BitVec.ofNat 64 (reservation c.request).newCount)
    let m2 := patchWord m1 (p.physical (c.queue ((reservation c.request).offset + 24))) 0
    let m3 := patchWord m2 (p.physical (c.queue (reservation c.request).offset)) (BitVec.ofNat 64 size)
    let m4 := patchWord m3 (p.physical (c.queue ((reservation c.request).offset + 8))) kind
    let loaded (m : Machine) := mappedBytes (p.view m) (c.slot ((8 : Nat) * i.val)) 8
    have h1 : loaded m1 = loaded m0 :=
      keep 16 _ (.inr count) (recordSpan e.layout e.stateValid count) m0
    have h2 : loaded m2 = loaded m1 :=
      keep ((reservation c.request).offset + 24) 0 (.inr (cell 3))
        (recordSpan e.layout e.stateValid (cell 3)) m1
    have h3 : loaded m3 = loaded m2 :=
      keep (reservation c.request).offset _ (.inr cell0)
        (recordSpan e.layout e.stateValid cell0) m2
    have h4 : loaded m4 = loaded m3 :=
      keep ((reservation c.request).offset + 8) kind (.inr (cell 1))
        (recordSpan e.layout e.stateValid (cell 1)) m3
    have h5 := preserveSlot e i 3 separate m4 (BitVec.ofNat 64 (reservation c.request).offset)
    exact h5.trans (h4.trans (h3.trans (h2.trans h1)))
  · rw [reserved_no e yes]

theorem loaded_offset {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (yes : c.request.fits) :
    mappedBytes (p.view (reserved c p s)) (c.slot 24) 8 = BitVec.ofNat 64 (reservation c.request).offset := by
  rw [reserved_yes e yes]
  exact writeSlot e 3 ((offerStores c |>.take 4).foldl (patchAt p) (stackWrites c p s))
    (BitVec.ofNat 64 (reservation c.request).offset)

theorem finalMemory_yes {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (yes : c.request.fits) :
    (result c p s).mem = (patchWord (reserved c p s)
      (p.physical (c.queue ((reservation c.request).offset+16))) c.request.connection).mem := by
  rw [reserved_yes e yes]
  simp only [result, reference, if_pos yes]
  unfold offerStores patchAt
  rfl

theorem finalMemory_no {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (no : ¬ c.request.fits) : (result c p s).mem = (reserved c p s).mem := by
  rw [reserved_no e no]
  simp [result, reference, no]

end Libp2p.QClose.RISCV64
