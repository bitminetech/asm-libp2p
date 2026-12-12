import Proofs.QResetRISCV64Serial
import Proofs.QResetRISCV64Schedule
import Requirements.QResetRISCV64Equal

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord region_contains_offset)
open ShellPollSet.RISCV64 (patchWord_outside)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 9000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

macro "leaf_data_owned" : term =>
  pure (Lean.mkIdent ((Lean.Name.num `_private.Proofs.QEventRISCV64Equal 0) ++ `Libp2p.QEvent.RISCV64.data_owned))

theorem trace_length {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) :
    (trace c).length = if c.request.fits then 39 else 25 := by
  by_cases fits : c.request.fits
  · have enough : c.offer.request.enough := (reservation_fits _ b.layout).mpr fits
    simp [trace, prefixTrace, suffixTrace, QEvent.RISCV64.trace, QEvent.RISCV64.path, fits, enough]
  · have enough : ¬ c.offer.request.enough := fun h => fits ((reservation_fits _ b.layout).mp h)
    simp [trace, prefixTrace, suffixTrace, QEvent.RISCV64.trace, QEvent.RISCV64.path, fits, enough]

private theorem wrapper_contains {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) (i : Fin 21) :
    c.text.Contains (sitePC c.base i) :=
  region_contains_offset _ b.textValid _ (by
    have fit := site_bounds (show siteAt i ∈ sites from List.getElem_mem i.isLt)
    change (siteAt i).offset + 4 ≤ 52 ∧ _ at fit
    change (siteAt i).offset < 52
    omega)

private theorem leaf_contains {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s)
    {site : QEvent.RISCV64.Site} (listed : site ∈ QEvent.RISCV64.sites) :
    c.leafText.Contains (c.offer.base + BitVec.ofNat 64 site.offset) :=
  region_contains_offset _ b.leafValid _ (by
    have fit := (QEvent.RISCV64.site_bounds listed).1
    change site.offset < QEvent.RISCV64.executableExtent
    omega)

theorem trace_pc {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) {e : Observation}
    (h : e ∈ trace c) : c.text.Contains e.pc ∨ c.leafText.Contains e.pc := by
  simp only [trace, List.mem_append] at h
  rcases h with (pre | middle) | tail
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp pre
    exact .inl (wrapper_contains b i)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp middle
    exact .inr (leaf_contains b (show QEvent.RISCV64.siteAt i ∈ QEvent.RISCV64.sites from List.getElem_mem i.isLt))
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp tail
    exact .inl (wrapper_contains b i)

private theorem wrapper_access {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) {i : Fin 21}
    (status : i.val = 17 → c.request.fits) (wr : Bool) (a : Address) (n : Nat)
    (room : (wrapperEvent c i).data = some (wr, a, n)) (j : Nat) (inside : j < n) :
    Accessible c (a + BitVec.ofNat 64 j) := by
  dsimp only [wrapperEvent] at room
  split at room
  all_goals simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at room
  all_goals obtain ⟨_, rfl, rfl⟩ := room
  · exact .inl (slotSpan b.frameValid 40 (by decide) j inside)
  · exact .inr (.inr (region_contains_offset _ b.inputValid _ inside))
  · exact .inl (slotSpan b.frameValid 24 (by decide) j inside)
  · exact .inl (slotSpan b.frameValid 32 (by decide) j inside)
  · exact .inl (slotSpan b.frameValid 0 (by decide) j inside)
  · exact .inl (slotSpan b.frameValid 8 (by decide) j inside)
  · exact .inl (slotSpan b.frameValid 24 (by decide) j inside)
  · exact .inl (slotSpan b.frameValid 16 (by decide) j inside)
  · exact .inl (slotSpan b.frameValid 32 (by decide) j inside)
  · exact .inr (.inl (recordSpan b.layout b.stateValid
      ⟨status (by assumption), .inr ⟨2, rfl⟩⟩ j inside))
  · exact .inl (slotSpan b.frameValid 40 (by decide) j inside)

theorem trace_access {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) {e : Observation}
    (h : e ∈ trace c) (wr : Bool) (a : Address) (n : Nat) (access : e.data = some (wr, a, n))
    (j : Nat) (within : j < n) : Accessible c (a + BitVec.ofNat 64 j) := by
  simp only [trace, List.mem_append] at h
  rcases h with (pre | middle) | tail
  · obtain ⟨i, listed, rfl⟩ := List.mem_map.mp pre
    refine wrapper_access b (fun impossible => ?_) wr a n access j within
    exfalso
    simp at listed
    rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  · rcases leaf_data_owned (reservation_layout c.request b.layout) middle access j within with
      ⟨i, hi, same⟩ | ⟨i, hi, same⟩ | ⟨i, hi, same⟩
    · rw [same]
      exact .inr (.inl (region_contains_offset _ b.stateValid _ hi))
    · rw [same]
      exact .inl (region_contains_offset _ b.frameValid _ (by change i < 48; omega))
    · rw [same]
      exact .inl (slotSpan b.frameValid 16 (by decide) i hi)
  · obtain ⟨i, listed, rfl⟩ := List.mem_map.mp tail
    refine wrapper_access b (fun atWrite => ?_) wr a n access j within
    by_cases fits : c.request.fits
    · exact fits
    · exfalso
      simp [fits] at listed
      rcases listed with rfl | rfl | rfl | rfl <;> contradiction

theorem frame_memory {c : Call} {p : Mapping} {s : Machine} (_b : Entry c p s) (a : Address)
    (notWritten : ¬ AllowedPhysical c p a) :
    (result c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
  have no (ptr : Address) (allowed : c.writable ptr) (i : Nat) (inside : i < 8) :
      a ≠ p.physical ptr + BitVec.ofNat 64 i := fun same => notWritten ⟨ptr, allowed, i, inside, same⟩
  have unchanged (off : Nat) (allowed : c.slotWord (c.slot off)) (t : Machine) (w : Address) :
      (patchWord t (p.physical (c.slot off)) w).mem[a.toNat]? = t.mem[a.toNat]? :=
    patchWord_outside _ _ _ _ (no _ (.inl allowed))
  have stack : (stackWrites c p s).mem[a.toNat]? = s.mem[a.toNat]? := by
    simp only [stackWrites]
    rw [unchanged 8 ⟨1, rfl⟩, unchanged 0 ⟨0, rfl⟩, unchanged 32 ⟨4, rfl⟩,
      unchanged 24 ⟨3, rfl⟩, unchanged 40 ⟨5, rfl⟩]
  by_cases fits : c.request.fits
  · let start := QRoom.headerBytes + c.request.header.count.toNat
    have handle : c.writable (c.queue (start + 16)) := .inr ⟨fits, .inr ⟨2, rfl⟩⟩
    have kind : c.writable (c.queue (start + 8)) := .inr ⟨fits, .inr ⟨1, rfl⟩⟩
    have size : c.writable (c.queue start) := .inr ⟨fits, .inr ⟨0, by
      change c.queue start = c.queue (start + 0)
      simp⟩⟩
    have last : c.writable (c.queue (start + 24)) := .inr ⟨fits, .inr ⟨3, rfl⟩⟩
    have count : c.writable (c.queue 16) := .inr ⟨fits, .inl rfl⟩
    simp only [result, reference, if_pos fits]
    rw [patchWord_outside _ _ _ _ (no _ handle), unchanged 16 ⟨2, rfl⟩,
      patchWord_outside _ _ _ _ (no _ kind), patchWord_outside _ _ _ _ (no _ size),
      patchWord_outside _ _ _ _ (no _ last), patchWord_outside _ _ _ _ (no _ count)]
    exact stack
  · simpa only [result, reference, if_neg fits] using stack

private theorem fetch_injective {x y : QEvent.RISCV64.Encoding}
    (h : x.fetchResult = y.fetchResult) : x = y := by
  cases x <;> cases y <;> simp_all [QEvent.RISCV64.Encoding.fetchResult]

private theorem step_unique {c : Call} {p : Mapping} {start s t u : Machine} {e f : Observation}
    (b : Entry c p start) (one : Step c s t e) (two : Step c s u f) : t = u := by
  cases one with
  | wrapper i left =>
    cases two with
    | wrapper j right =>
      obtain ⟨_, fetched, decode, retire⟩ := left
      obtain ⟨_, fetched', decode', retire'⟩ := right
      have enc := fetch_injective (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [enc] at decode retire
      have inst := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [inst] at retire
      exact (EStateM.Result.ok.inj (retire.symm.trans retire')).2
    | callee right =>
      obtain ⟨site, listed, _, atSite, _⟩ := right.site
      have atWrapper := left.1
      have same := Option.some.inj (atWrapper.symm.trans atSite)
      exact False.elim (b.textApart _ (wrapper_contains b i) (same.symm ▸ leaf_contains b listed))
  | callee left =>
    cases two with
    | wrapper j right =>
      obtain ⟨site, listed, _, atSite, _⟩ := left.site
      have same := Option.some.inj (right.1.symm.trans atSite)
      exact False.elim (b.textApart _ (wrapper_contains b j) (same.symm ▸ leaf_contains b listed))
    | callee right =>
      obtain ⟨site, _, _, _, fetched, decode, retire, _⟩ := left.site
      obtain ⟨site', _, _, _, fetched', decode', retire', _⟩ := right.site
      have enc := fetch_injective (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [enc] at decode retire
      have inst := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [inst] at retire
      exact (EStateM.Result.ok.inj (retire.symm.trans retire')).2

theorem unique {c : Call} {p : Mapping} {start s t u : Machine} {events : List Observation}
    (b : Entry c p start) (one : Retires c events s t) (two : Retires c events s u) : t = u := by
  induction one generalizing u with
  | done => cases two; rfl
  | next current _ ih =>
    cases two with
    | next other rest => exact ih ((step_unique b current other).symm ▸ rest)

end Libp2p.QReset.RISCV64
