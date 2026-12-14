import Proofs.QCloseRISCV64Execution

namespace Libp2p.QClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open Handle.RISCV64 (Encoding)
open VarintLength.RISCV64 (patchWord region_contains_offset)
open ShellPollSet.RISCV64 (patchWord_outside)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] VarintLength.RISCV64.patchWord

private theorem encoding_injective {a b : Encoding} (eq : a.fetchResult = b.fetchResult) : a = b := by
  cases a <;> cases b <;> simp_all [Encoding.fetchResult]

private theorem wrapperPC {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) (i : Fin 21) :
    c.text.Contains (sitePC c.base i) := by
  have mem : siteAt i ∈ sites := List.getElem_mem i.isLt
  exact region_contains_offset _ e.textValid _ (by change (siteAt i).offset < executableExtent; have := (site_bounds mem).1; omega)

private theorem leafPC {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {row : QEvent.RISCV64.Site} (mem : row ∈ QEvent.RISCV64.sites) :
    c.leafText.Contains (c.offer.base + BitVec.ofNat 64 row.offset) := by
  apply region_contains_offset _ e.leafValid
  exact (by decide +kernel : ∀ r ∈ QEvent.RISCV64.sites, r.offset < QEvent.RISCV64.executableExtent) _ mem

private theorem step_deterministic {c : Call} {p : Mapping} {initial s t u : Machine}
    (e : Entry c p initial) {a b : Observation} (left : Step c s t a) (right : Step c s u b) : t = u := by
  cases left with
  | wrapper i stepped =>
    obtain ⟨pc, fetched, decoded, retired⟩ := stepped
    cases right with
    | wrapper j other =>
      obtain ⟨_, fetched', decoded', retired'⟩ := other
      have enc := encoding_injective (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [enc] at decoded retired
      have instr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [instr] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2
    | callee other =>
      obtain ⟨row, mem, _, pc', _⟩ := other.site
      have same := Option.some.inj (pc.symm.trans pc')
      exact False.elim (e.textApart _ (wrapperPC e i) (same.symm ▸ leafPC e mem))
  | callee stepped =>
    obtain ⟨row, mem, _, pc, fetched, decoded, retired, _⟩ := stepped.site
    cases right with
    | wrapper i other =>
      have same := Option.some.inj (other.1.symm.trans pc)
      exact False.elim (e.textApart _ (wrapperPC e i) (same.symm ▸ leafPC e mem))
    | callee other =>
      obtain ⟨_, _, _, _, fetched', decoded', retired', _⟩ := other.site
      have enc := encoding_injective (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [enc] at decoded retired
      have instr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [instr] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2

theorem run_deterministic {c : Call} {p : Mapping} {initial s t u : Machine}
    (e : Entry c p initial) {events : List Observation}
    (left : Retires c events s t) (right : Retires c events s u) : t = u := by
  induction left generalizing u with
  | done => cases right; rfl
  | next a _ ih =>
    cases right with
    | next b rest =>
      have eq := step_deterministic e a b
      cases eq
      exact ih rest

private theorem step_away {c : Call} {p : Mapping} {initial s t : Machine}
    (e : Entry c p initial) {event : Observation} (step : Step c s t event) : event.pc ≠ c.returnPC := by
  cases step with
  | wrapper i _ => exact fun eq => e.returnAway.1 (eq ▸ wrapperPC e i)
  | callee h =>
    obtain ⟨row, mem, _, _, _, _, _, eq⟩ := h.site
    rw [eq]
    exact fun atReturn => e.returnAway.2 (atReturn ▸ leafPC e mem)

theorem trace_away {c : Call} {p : Mapping} {initial s t : Machine}
    (e : Entry c p initial) {events : List Observation} (run : Retires c events s t)
    {event : Observation} (mem : event ∈ events) : event.pc ≠ c.returnPC := by
  induction run with
  | done => simp at mem
  | next step _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact step_away e step
    · exact ih rest

private theorem stack_owned {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (write : Bool) (off : Nat) (bound : off + 8 ≤ 48) (i : Nat) (within : i < 8) :
    InOwned c write (c.slot off + BitVec.ofNat 64 i) :=
  .inl (slotSpan e.frameValid off bound i within)

private theorem record_owned {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {a : Address} (word : c.recordWord a) (i : Nat) (within : i < 8) :
    InOwned c true (a + BitVec.ofNat 64 i) :=
  .inr ⟨word.1, recordSpan e.layout e.stateValid word i within⟩

private theorem wrapper_data {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (site : Fin 21) (store : site.val = 17 → c.request.fits)
    {write : Bool} {addr : Address} {width : Nat}
    (data : (wrapperEvent c site).data = some (write, addr, width)) (i : Nat) (hi : i < width) :
    InOwned c write (addr + BitVec.ofNat 64 i) := by
  obtain ⟨index, bound⟩ := site
  have casesIndex : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 ∨ index = 13 ∨ index = 14 ∨ index = 15 ∨ index = 16 ∨ index = 17 ∨ index = 18 ∨ index = 19 ∨ index = 20 := by omega
  rcases casesIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [wrapperEvent, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data
  all_goals obtain ⟨rfl, rfl, rfl⟩ := data
  · exact stack_owned e true 0 (by decide) i hi
  · exact .inr (.inr (region_contains_offset _ e.inputValid i hi))
  · exact stack_owned e true 32 (by decide) i hi
  · exact stack_owned e true 40 (by decide) i hi
  · exact stack_owned e true 8 (by decide) i hi
  · exact stack_owned e true 16 (by decide) i hi
  · exact stack_owned e false 24 (by decide) i hi
  · exact stack_owned e false 32 (by decide) i hi
  · exact stack_owned e false 40 (by decide) i hi
  · exact record_owned e ⟨store rfl, .inr ⟨2, rfl⟩⟩ i hi
  · exact stack_owned e false 0 (by decide) i hi

private theorem leaf_data {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (site : Fin 20) (member : site ∈ QEvent.RISCV64.path c.offer)
    {write : Bool} {addr : Address} {width : Nat}
    (data : (QEvent.RISCV64.expectedEvent c.offer site).data = some (write, addr, width))
    (i : Nat) (hi : i < width) : InOwned c write (addr + BitVec.ofNat 64 i) := by
  have fit (h : site.val = 10 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14) : c.request.fits := by
    by_cases yes : c.request.fits
    · exact yes
    · exfalso
      have fail : ¬ c.offer.request.enough := fun h => yes ((reservation_fits _ e.layout).mp h)
      simp [QEvent.RISCV64.path, fail] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (show ¬ _ by decide) h
  obtain ⟨index, bound⟩ := site
  have casesIndex : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 ∨ index = 10 ∨ index = 11 ∨ index = 12 ∨ index = 13 ∨ index = 14 ∨ index = 15 ∨ index = 16 ∨ index = 17 ∨ index = 18 ∨ index = 19 := by omega
  rcases casesIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [QEvent.RISCV64.expectedEvent, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at data
  all_goals obtain ⟨rfl, rfl, rfl⟩ := data
  · exact stack_owned e false 8 (by decide) i hi
  · change InOwned c false (c.slot 8 + 8#64 + BitVec.ofNat 64 i)
    rw [span_slot c 8 8]
    exact stack_owned e false 16 (by decide) i hi
  · have capacity : 24 + c.request.header.count.toNat ≤ c.request.header.size.toNat := e.layout.2.1
    refine .inr (.inl ?_)
    change c.state.Contains (c.events + 0#64 + BitVec.ofNat 64 i)
    rw [BitVec.add_zero]
    exact region_contains_offset _ e.stateValid i (by change i < c.request.header.size.toNat; omega)
  · have capacity : 24 + c.request.header.count.toNat ≤ c.request.header.size.toNat := e.layout.2.1
    refine .inr (.inl ?_)
    change c.state.Contains (c.events + BitVec.ofNat 64 16 + BitVec.ofNat 64 i)
    rw [VarintLength.RISCV64.address_offset]
    exact region_contains_offset _ e.stateValid _ (by change 16 + i < c.request.header.size.toNat; omega)
  · exact record_owned e ⟨fit (.inl rfl), .inl rfl⟩ i hi
  · exact record_owned e ⟨fit (.inr (.inl rfl)), .inr ⟨3, rfl⟩⟩ i hi
  · exact record_owned e ⟨fit (.inr (.inr (.inl rfl))), .inr ⟨0, by change c.queue _ = c.queue (_ + 0); rw [Nat.add_zero]; rfl⟩⟩ i hi
  · exact record_owned e ⟨fit (.inr (.inr (.inr rfl))), .inr ⟨1, rfl⟩⟩ i hi
  · exact stack_owned e true 24 (by decide) i hi

theorem trace_owned {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {event : Observation} (member : event ∈ trace c) {write : Bool} {addr : Address} {width : Nat}
    (data : event.data = some (write, addr, width)) (i : Nat) (hi : i < width) :
    InOwned c write (addr + BitVec.ofNat 64 i) := by
  rcases List.mem_append.mp member with beginning | suffix
  · rcases List.mem_append.mp beginning with first | middle
    · obtain ⟨site, present, rfl⟩ := List.mem_map.mp first
      apply wrapper_data e site _ data i hi
      intro eq
      simp [prefixTrace] at present
      rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact False.elim ((show ¬ _ by decide) eq)
    · obtain ⟨site, present, rfl⟩ := List.mem_map.mp middle
      exact leaf_data e site present data i hi
  · obtain ⟨site, present, rfl⟩ := List.mem_map.mp suffix
    apply wrapper_data e site _ data i hi
    intro eq
    by_cases fits : c.request.fits
    · exact fits
    · exfalso
      simp [suffixTrace, fits] at present
      rcases present with rfl | rfl | rfl | rfl <;> exact (show ¬ _ by decide) eq

private theorem untouched {c : Call} {p : Mapping} {a : Address}
    (away : ¬ WriteAllowed c p a) {address : Address} (ok : c.writable address)
    (s : Machine) (v : Address) :
    (patchWord s (p.physical address) v).mem[a.toNat]? = s.mem[a.toNat]? :=
  patchWord_outside _ _ _ _ (fun i h eq => away ⟨address, ok, i, h, eq⟩)

private theorem stores_frame {c : Call} {p : Mapping} {a : Address}
    (away : ¬ WriteAllowed c p a) (rows : List (Address × Address))
    (allowed : ∀ item ∈ rows, c.writable item.1) (s : Machine) :
    ((rows.foldl (patchAt p) s).mem[a.toNat]?) = s.mem[a.toNat]? := by
  induction rows generalizing s with
  | nil => rfl
  | cons head tail ih =>
    exact (ih (fun addr member => allowed addr (List.mem_cons_of_mem _ member)) (patchAt p s head)).trans
      (untouched away (allowed head List.mem_cons_self) s head.2)

theorem result_frame {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    (a : Address) (away : ¬ WriteAllowed c p a) :
    (result c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  have stack : (stackWrites c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
    have w0 : c.writable (c.slot 0) := slot_permitted c 0
    have w8 : c.writable (c.slot 8) := slot_permitted c 1
    have w16 : c.writable (c.slot 16) := slot_permitted c 2
    have w32 : c.writable (c.slot 32) := slot_permitted c 4
    have w40 : c.writable (c.slot 40) := slot_permitted c 5
    simp only [stackWrites, untouched away w16, untouched away w8, untouched away w40,
      untouched away w32, untouched away w0]
  by_cases fit : c.request.fits
  · have w : c.writable (c.queue ((reservation c.request).offset + 16)) :=
      .inr ⟨fit, .inr ⟨2, rfl⟩⟩
    rw [finalMemory_yes e fit, untouched away w, reserved_yes e fit]
    exact (stores_frame away (offerStores c) (fun _ h => store_member fit h) _).trans stack
  · rw [finalMemory_no e fit, reserved_no e fit]
    exact stack

theorem public_trace {c d : Call} (same : PublicSame c d) : trace c = trace d := by
  rcases c with ⟨base, events, input, stack, ret, ⟨header, conn⟩⟩
  rcases d with ⟨otherBase, otherEvents, otherInput, otherStack, otherRet, ⟨otherHeader, otherConn⟩⟩
  rcases same with ⟨bases, queues, inputs, stacks, headers⟩
  change base = otherBase at bases
  change events = otherEvents at queues
  change input = otherInput at inputs
  change stack = otherStack at stacks
  change header = otherHeader at headers
  subst otherBase otherEvents otherInput otherStack otherHeader
  rfl

end Libp2p.QClose.RISCV64
