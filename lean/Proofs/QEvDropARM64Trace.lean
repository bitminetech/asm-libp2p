import Requirements.QEvDropARM64Equal
import Proofs.CopyARM64TraceBounds

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span)

private theorem scan_length (base part : Addr) (cursor accepted : Nat) (events : Events) :
    (scanTrace base part cursor events accepted).length ≤ 3 + 7 * events.length := by
  induction events generalizing cursor accepted with
  | nil => cases accepted <;> simp [scanTrace]
  | cons record rest ih =>
    cases accepted with
    | zero => simp [scanTrace]; omega
    | succ n =>
      have tail := ih (cursor + record.length) n
      simp only [scanTrace, List.length_append, List.length_map, List.length_range, List.length_cons]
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

private theorem equal_scan (base part : Addr) (cursor accepted : Nat)
    {left right : Events} (widths : left.map List.length = right.map List.length) :
    scanTrace base part cursor left accepted = scanTrace base part cursor right accepted := by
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

theorem trace_depends_on_lengths {base : Addr} {s t : State} {left right : Events} {accepted : Nat}
    (queue : stateAddress s = stateAddress t) (input : inputAddress s = inputAddress t)
    (stack : s.sp = t.sp) (widths : left.map List.length = right.map List.length) :
    trace base s left accepted = trace base t right accepted := by
  have skipped : removed left accepted = removed right accepted :=
    widths_byteCount (widths_take accepted widths)
  have stays : retainedCount left accepted = retainedCount right accepted :=
    widths_byteCount (widths_drop accepted widths)
  have job : wordJob left accepted = wordJob right accepted := by
    have retained : byteCount (remaining left accepted) = byteCount (remaining right accepted) := stays
    simp [wordJob, copyJob, skipped, retained]
  unfold trace
  have scans : scanTrace base (partAddress s) 0 left accepted =
      scanTrace base (partAddress t) 0 right accepted := by
    unfold partAddress
    rw [queue]
    exact equal_scan _ _ _ _ widths
  simp only [scans]
  simp [setupTrace, prepareTrace, copyTrace, returnTrace, sourceAddress, slot, frame, partAddress,
    countAddress, queue, input, stack, job, skipped, stays]

theorem wrapper_timing : instructions.all timingSafe = true := by decide +kernel

theorem trace_bound (base : Addr) (s : State) (records : Events) (accepted : Nat)
    (valid : accepts records) :
    (trace base s records accepted).length ≤ 61 + 7 * records.length + 6 * retainedCount records accepted := by
  let count := BitVec.ofNat 64 (retainedCount records accepted)
  let src := sourceAddress s records accepted
  let dst := partAddress s
  have bound := valid.1
  have accounting := count_conservation records accepted
  have fits : retainedCount records accepted < 2^64 := by
    unfold retainedCount
    unfold capacity at bound
    omega
  have countNat : count.toNat = retainedCount records accepted := Nat.mod_eq_of_lt fits
  have head := Copy.ARM64.validationLength (callee base) (slot s 16) (wordJob records accepted)
  have scan := scan_length base dst 0 accepted records
  have words := Copy.ARM64.passesLength true (callee base) (count.toNat / 8) src dst
  have bytes := Copy.ARM64.passesLength false (callee base) (count.toNat % 8)
    (src + BitVec.ofNat 64 (8 * (count.toNat / 8))) (dst + BitVec.ofNat 64 (8 * (count.toNat / 8)))
  change (setupTrace base s ++ scanTrace base dst 0 records accepted ++ prepareTrace base s ++
    (Copy.ARM64.validationEvents (callee base) (slot s 16) (wordJob records accepted) ++
      Copy.ARM64.outcomeEvents (callee base) (0, some (src, dst, count))) ++ returnTrace base s).length ≤ _
  simp only [Copy.ARM64.outcomeEvents, Copy.ARM64.exitEvents, Copy.ARM64.exitFor, Copy.ARM64.mixedEvents,
    List.length_append, List.length_cons, List.length_nil, setupTrace, prepareTrace, returnTrace,
    List.length_map, List.length_range]
  omega

end Libp2p.QEvDrop.ARM64
