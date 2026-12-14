import Proofs.AppStreamRISCV64Fields
import Proofs.AppStreamPublic

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

open Slot.RISCV64 (Encoding)

omit placement inner in
private theorem encoding_eq {x y : Encoding} (same : Slot.RISCV64.Encoding.fetchResult x =
    Slot.RISCV64.Encoding.fetchResult y) : x = y := by
  cases x <;> cases y <;> simp_all [Slot.RISCV64.Encoding.fetchResult]

omit placement in
private theorem streamUnique {d : Stream.RISCV64.Call} {event : Stream.RISCV64.Event}
    (a : Stream.RISCV64.Step d event s t) (b : Stream.RISCV64.Step d event s u) : t = u := by
  cases a with
  | wrapper _ fetched _ =>
    cases b with
    | wrapper _ fetched' _ =>
      exact (EStateM.Result.ok.inj (fetched.2.2.2.symm.trans fetched'.2.2.2)).2
  | leaf _ run =>
    cases b with
    | leaf _ run' =>
      obtain ⟨site, _, _, _, fetch, decode, retired, _⟩ := run.site
      obtain ⟨site', _, _, _, fetch', decode', retired', _⟩ := run'.site
      have same := encoding_eq (EStateM.Result.ok.inj (fetch.symm.trans fetch')).1
      rw [same] at decode retired
      have instr := (EStateM.Result.ok.inj (decode.symm.trans decode')).1
      rw [instr] at retired
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2

theorem Step.unique {event : Event}
    (first : Step c event s t) (second : Step c event s u) : t = u := by
  cases first with
  | wrapper _ fetched _ =>
    cases second with
    | wrapper _ fetched' _ =>
      exact (EStateM.Result.ok.inj (fetched.2.2.2.symm.trans fetched'.2.2.2)).2
  | stream _ run =>
    cases second with
    | stream _ run' => exact streamUnique run run'

theorem Retires.unique {events : List Event}
    (first : Retires c events s t) (second : Retires c events s u) : t = u := by
  induction first generalizing u with
  | done => cases second; rfl
  | step edge _ ih =>
    cases second with
    | step edge' tail' =>
      cases edge.unique edge'
      exact ih tail'

theorem wrapperData (b : Boundary c p s) {addr : Address} {n : Nat}
    (path : i ∈ prefixPath ∨ i ∈ suffixPath c p s)
    (data : (wrapperEvent c (c.live p s) i).data = some (addr, n)) :
    n = 8 ∧ (c.readable addr ∨ c.frameWord addr ∨ addr = c.output) := by
  have field (f : Nat) (limit : f + 8 ≤ Stream.stride) (align : f % 8 = 0)
      (here : i.val = 11 ∨ i.val = 14) :
      c.readable (c.node + BitVec.ofNat 64 (c.live p s + f)) := by
    have nz : c.live p s ≠ 0 := by
      intro empty
      simp [prefixPath, suffixPath, empty] at path
      omega
    obtain ⟨fits, aligned⟩ := fieldBounds b.geometry nz f limit align
    exact .inr (.inr ⟨_, fits, aligned, rfl⟩)
  unfold wrapperEvent at data
  split at data <;> simp only [Option.some.injEq, Prod.mk.injEq] at data
  all_goals first | contradiction | rcases data with ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨rfl, .inr (.inl (slotWord c 3))⟩
    | exact ⟨rfl, .inr (.inl (slotWord c 0))⟩
    | exact ⟨rfl, .inr (.inl (slotWord c 1))⟩
    | exact ⟨rfl, .inr (.inl (slotWord c 2))⟩
    | exact ⟨rfl, .inl (field kindField (by decide) (by decide) (by omega))⟩
    | exact ⟨rfl, .inl (field flagsField (by decide) (by decide) (by omega))⟩
    | exact ⟨rfl, .inr (.inr rfl)⟩

theorem authorized (e : Entry c p s) {event : Event} (member : event ∈ trace c p s)
    {addr : Address} {n : Nat} (data : (event.exposed c).data = some (addr, n)) :
    n = 8 ∧ (c.readable addr ∨ c.frameWord addr ∨ addr = c.output) := by
  simp only [trace, List.mem_append] at member
  rcases member with first | nested | last
  · obtain ⟨k, h, rfl⟩ := List.mem_map.mp first
    exact wrapperData e.1 (.inl h) data
  · obtain ⟨obs, h, rfl⟩ := List.mem_map.mp nested
    obtain ⟨t, call⟩ := invocation e.1 e.2
    rw [invocationTrace e.1 call] at h
    have input : Stream.RISCV64.Entry c.streamCall p t :=
      ⟨nested_boundary e.1 call, call.loaded.stream, call.loaded.slot⟩
    obtain ⟨_, _, _, _, accesses⟩ := Stream.RISCV64.equal.memorySafety _ _ _ input
    obtain ⟨width, ok⟩ := accesses obs h addr n data
    exact ⟨width, ok.imp (headingRead e.1.geometry _) nestedWrite⟩
  · obtain ⟨k, h, rfl⟩ := List.mem_map.mp last
    exact wrapperData e.1 (.inr h) data

theorem publicTrace {q : Mapping} (b : Boundary c p s)
    (h : c.handle p s = c.handle q t)
    (words : ∀ off, off + 8 ≤ c.extent → off % 8 = 0 → c.wordAt p s off = c.wordAt q t off) :
    trace c p s = trace c q t := by
  let slot := Stream.RISCV64.leafCall c.streamCall
  have handle : slot.handle p s = slot.handle q t := h
  have header (inside : Slot.low32 (slot.handle p s) < Slot.countWord slot.table) :
      slot.header p s = slot.header q t := by
    obtain ⟨off, fit, aligned, offset⟩ :=
      Slot.indexed_offset slot.table (Stream.valid_slot b.geometry) (slot.handle p s) inside
    unfold Slot.RISCV64.Call.header
    rw [← handle]
    change mappedBytes (p.view s) (slot.state + Slot.offsetWord slot.table (slot.handle p s)) 8 =
      mappedBytes (q.view t) (slot.state + Slot.offsetWord slot.table (slot.handle p s)) 8
    rw [offset]
    exact words off fit aligned
  have nested : Stream.RISCV64.trace c.streamCall p s = Stream.RISCV64.trace c.streamCall q t := by
    rw [Stream.RISCV64.trace, Stream.RISCV64.trace, Stream.RISCV64.leafTrace_eq handle header]
  obtain ⟨same, fields⟩ := sameChoice b.geometry h words
  change c.live p s = c.live q t at same
  change c.live q t ≠ 0 → ∀ f, f % 8 = 0 → f + 8 ≤ Stream.stride →
    c.wordAt p s (c.live q t + f) = c.wordAt q t (c.live q t + f) at fields
  have path : suffixPath c p s = suffixPath c q t := by
    simp only [suffixPath, same]
    by_cases gone : c.live q t = 0
    · simp only [gone, if_true]
    · rw [fields gone kindField (by decide) (by decide), fields gone flagsField (by decide) (by decide)]
  simp only [trace, nested, same, path]

end Libp2p.AppStream.RISCV64
