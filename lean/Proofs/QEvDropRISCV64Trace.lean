import Proofs.QEvDropRISCV64Schedule

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

private theorem scan_length (c : Call) (cursor accepted : Nat) (events : Events) :
    (scanTrace c cursor events accepted).length ≤ 3 + 7 * events.length := by
  induction events generalizing cursor accepted with
  | nil => cases accepted <;> simp [scanTrace]
  | cons record rest ih =>
    cases accepted with
    | zero => simp [scanTrace]; omega
    | succ n =>
      have tail := ih (cursor + record.length) n
      simp only [scanTrace, List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
      omega

private theorem widths_byteCount {left right : Events}
    (widths : left.map List.length = right.map List.length) :
    byteCount left = byteCount right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons _ _ => simp at widths
  | cons record rest ih =>
    cases right with
    | nil => simp at widths
    | cons entry others =>
      simp only [List.map_cons, List.cons.injEq] at widths
      simp [byteCount, widths.1, ih widths.2]

private theorem widths_take {left right : Events} (accepted : Nat)
    (widths : left.map List.length = right.map List.length) :
    (left.take accepted).map List.length = (right.take accepted).map List.length := by
  rw [List.map_take, List.map_take, widths]

private theorem widths_drop {left right : Events} (accepted : Nat)
    (widths : left.map List.length = right.map List.length) :
    (left.drop accepted).map List.length = (right.drop accepted).map List.length := by
  rw [List.map_drop, List.map_drop, widths]

private theorem equal_scan (c : Call) (cursor accepted : Nat)
    {left right : Events} (widths : left.map List.length = right.map List.length) :
    scanTrace c cursor left accepted = scanTrace c cursor right accepted := by
  induction left generalizing cursor accepted right with
  | nil =>
    cases right with
    | nil => rfl
    | cons _ _ => simp at widths
  | cons record rest ih =>
    cases right with
    | nil => simp at widths
    | cons entry others =>
      simp only [List.map_cons, List.cons.injEq] at widths
      cases accepted with
      | zero => rfl
      | succ n => simp [scanTrace, widths.1, ih (cursor + entry.length) n widths.2]


variable {xs ys : List Copy.RISCV64.Event}

theorem middleTrace.length (h : middleTrace c xs) :
    (trace c xs).length = (setupTrace c).length + (scanTrace c 0 c.records c.accepted).length +
        (prepareTrace c).length + (copySites c).length + (returnTrace c).length := by
  have heq : xs.length = (copySites c).length := by simpa using congrArg List.length h.1
  simp only [trace, List.length_append, List.length_map, heq]

theorem bound (e : Entry c p s) (h : middleTrace c xs) :
    (trace c xs).length ≤ 65 + 7 * c.records.length +
      7 * byteCount (remaining c.records c.accepted) := by
  have len := Copy.RISCV64.callTrace_length (wordJob c) (c.slot 48) c.events
  rw [Copy.RISCV64.callTrace, planned e.valid] at len
  have count := congrArg Copy.Job.count (serialized e.valid)
  change (wordJob c).count.toNat = byteCount (remaining c.records c.accepted) at count
  rw [count] at len
  rw [h.length]
  have hs := scan_length c 0 c.accepted c.records
  rw [show (setupTrace c).length = 6 from rfl,show (prepareTrace c).length = 17 from rfl,
    show (returnTrace c).length = 3 from rfl]
  unfold copySites
  omega

private theorem scan_call {d : Call} (base : c.base = d.base) (queue : c.events = d.events)
    (cursor n : Nat) (rs : Events) : scanTrace c cursor rs n = scanTrace d cursor rs n := by
  induction rs generalizing cursor n with
  | nil => cases n <;> simp [scanTrace, wrapperEvent, base]
  | cons r rs ih =>
    cases n <;> simp [scanTrace, ih, wrapperEvent, Call.queue, base, queue]

theorem public_shape {d : Call} (h : middleTrace c xs) (g : middleTrace d ys)
    (base : c.base = d.base) (queue : c.events = d.events)
    (input : c.input = d.input) (stack : c.stack = d.stack) (n : c.accepted = d.accepted)
    (widths : c.records.map List.length = d.records.map List.length) :
    (trace c xs).map Event.pc = (trace d ys).map Event.pc ∧
    (trace c xs).flatMap Event.accesses = (trace d ys).flatMap Event.accesses := by
  have skipped : removed c.records d.accepted = removed d.records d.accepted :=
    widths_byteCount (widths_take _ widths)
  have stays : byteCount (remaining c.records d.accepted) =
      byteCount (remaining d.records d.accepted) := widths_byteCount (widths_drop _ widths)
  have job : wordJob c = wordJob d := by simp [wordJob,copyJob,n,skipped,stays]
  have plan : leafPlan c = leafPlan d := by simp [leafPlan,Call.queue,n,skipped,stays,queue]
  have start : setupTrace c = setupTrace d := by
    simp [setupTrace,wrapperEvent,Call.queue,Call.slot,Call.frameBase,stack,input,queue,base]
  have last : returnTrace c = returnTrace d := by
    simp [returnTrace,wrapperEvent,Call.slot,Call.frameBase,stack,base]
  have writes : prepareTrace c = prepareTrace d := by
    simp [prepareTrace,wrapperEvent,Call.queue,Call.slot,Call.frameBase,stack,queue,base]
  have scans : scanTrace c 0 c.records c.accepted = scanTrace d 0 d.records d.accepted := by
    rw [n, scan_call base queue, equal_scan d 0 d.accepted widths]
  have pcs : (xs.map (Sum.inr : _ → Event)).map Event.pc =
      (ys.map (Sum.inr : _ → Event)).map Event.pc := by
    rw [List.map_map, List.map_map]
    change xs.map Prod.fst = ys.map Prod.fst
    rw [h.1,g.1,copySites,copySites,job,plan,base]
  have data : (xs.map (Sum.inr : _ → Event)).flatMap Event.accesses =
      (ys.map (Sum.inr : _ → Event)).flatMap Event.accesses := by
    rw [List.flatMap_map, List.flatMap_map]
    change xs.flatMap Prod.snd = ys.flatMap Prod.snd
    rw [h.2,g.2,copyAccesses,copyAccesses,job,plan]
    simp [Call.slot,Call.frameBase,stack]
  simp only [trace,start,last,writes,scans,List.map_append,List.flatMap_append,pcs,data,and_self]

end Libp2p.QEvDrop.RISCV64
