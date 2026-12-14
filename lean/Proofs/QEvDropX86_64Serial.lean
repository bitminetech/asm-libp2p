import Proofs.QEvDropX86_64Return
import Requirements.QEvDropX86_64Equal

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Copy.X86_64 (byteView)
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {base : Val} {s t u : Cpu} {records : Events} {accepted : Nat}

theorem serial (e : Entry base s records accepted) :
    ∃ t, Run base s records accepted t ∧ ABI s t ∧ referenceMatch s t records accepted := by
  obtain ⟨a, front, h⟩ := enter e
  obtain ⟨b, mid, pc, rc, abi, live, shadow, _⟩ := call e h
  obtain ⟨u, suffix, final, result⟩ := finish e h pc live abi (copyResult e shadow rc)
  exact ⟨u, ((front.append mid).append suffix), final, result⟩

theorem copyLength (e : Entry base s records accepted) (h : Ready base s t records accepted) :
    (copyTrace base s records accepted).length ≤ 38 + 8 * byteCount (remaining records accepted) := by
  have size := Copy.X86_64.callLength t
  have job := read_job e h.mem h.descriptor
  have fit := (retained_wellFormed records accepted e.valid).1
  have nat : (wordJob records accepted).count.toNat = byteCount (remaining records accepted) :=
    Nat.mod_eq_of_lt (show byteCount (remaining records accepted) < 2^64 by unfold capacity at fit; omega)
  rw [Copy.X86_64.callSites, Copy.X86_64.callPlan, job, h.source, h.state,
    planned_range s records accepted e.valid, nat] at size
  unfold copyTrace
  dsimp only
  rw [List.length_map, List.length_zip]
  exact Nat.le_trans (Nat.min_le_left _ _) size


private theorem scan_length (base part : Val) (cursor accepted : Nat) (events : Events) :
    (scanTrace base part cursor events accepted).length ≤ 4 + 7 * events.length := by
  induction events generalizing cursor accepted with
  | nil => cases accepted <;> simp [scanTrace]
  | cons record rest ih =>
    cases accepted with
    | zero => simp [scanTrace]; omega
    | succ n =>
      have tail := ih (cursor + record.length) n
      simp only [scanTrace, List.length_append, List.length_cons, List.length_nil]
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

private theorem equal_scan (base part : Val) (cursor accepted : Nat)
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

theorem trace_depends_on_lengths {base : Val} {s t : Cpu} {left right : Events} {accepted : Nat}
    (queue : stateAddress s = stateAddress t) (input : inputAddress s = inputAddress t)
    (stack : s.regs.rsp = t.regs.rsp) (widths : left.map List.length = right.map List.length) :
    trace base s left accepted = trace base t right accepted := by
  have skipped : removed left accepted = removed right accepted :=
    widths_byteCount (widths_take accepted widths)
  have stays : byteCount (remaining left accepted) = byteCount (remaining right accepted) :=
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
  simp [setupTrace, prepareTrace, copyTrace, returnTrace, slot, frame, partAddress,
    countAddress, queue, input, stack, job, skipped]

theorem observedPC (s : Cpu) (inst : Instr) : (VarintPut.X86_64.observe s inst).pc = s.rip := by
  unfold VarintPut.X86_64.observe
  split <;> rfl

theorem wrapperPC (s : Cpu) (inst : Instr) : (observed s inst).pc = s.rip := by
  unfold observed
  split <;> first | rfl | exact observedPC _ _

theorem wrapperBounds : ∀ i : Fin 26, offsets[i.val]! < image.length := by decide +kernel

theorem copyBounds : ∀ i : Copy.X86_64.Site,
    Copy.X86_64.offsets[i.val] < Copy.X86_64.image.length := by decide +kernel

theorem location {base : Val} {s t : Cpu} {event : Observation} (edge : Step base s t event) :
    Span base image.length event.pc ∨ Span (callee base) Copy.X86_64.image.length event.pc := by
  cases edge with
  | caller i _ pc _ =>
    exact .inl ⟨offsets[i.val]!, wrapperBounds i, (wrapperPC _ _).trans pc⟩
  | copy i _ pc _ =>
    exact .inr ⟨Copy.X86_64.offsets[i.val], copyBounds i, (observedPC _ _).trans pc⟩

theorem beforeReturn {base : Val} {s u v : Cpu} {events : List Observation} (e : Entry base s records accepted)
    (run : Retires base events u v) (event : Observation) (h : event ∈ events) :
    event.pc ≠ returnedTo s := by
  induction run with
  | done => cases h
  | next first _ ih =>
    rcases List.mem_cons.mp h with rfl | inside
    · intro eq
      have loc := location first
      rw [eq] at loc
      exact loc.elim e.returnOutside.1 e.returnOutside.2
    · exact ih inside

theorem provenance {base : Val} {s t : Cpu} {event : Observation} (edge : Step base s t event) :
    (∃ i : Fin 26, fetch base s = some instructions[i.val]! ∧
      t = step instructions[i.val]! s ∧ Span base image.length s.rip) ∨
    (∃ i : Copy.X86_64.Site, Copy.X86_64.fetch (callee base) s = some Copy.X86_64.instructions[i.val]! ∧
      t = step Copy.X86_64.instructions[i.val]! s ∧ Span (callee base) Copy.X86_64.image.length s.rip) := by
  cases edge with
  | caller i _ pc fetched =>
    exact .inl ⟨i, fetched, rfl, offsets[i.val]!, wrapperBounds i, pc⟩
  | copy i _ pc fetched =>
    exact .inr ⟨i, fetched, rfl, Copy.X86_64.offsets[i.val], copyBounds i, pc⟩

theorem uniqueStep {base : Val} {u s t v : Cpu} {event : Observation} (e : Entry base u records accepted)
    (one : Step base s t event) (two : Step base s v event) : t = v := by
  rcases provenance one with ⟨_, x, ht, a⟩ | ⟨_, x, ht, a⟩ <;>
    rcases provenance two with ⟨_, y, hv, b⟩ | ⟨_, y, hv, b⟩
  · rw [ht, hv, Option.some.inj (x.symm.trans y)]
  · exact (e.imagesApart _ a b).elim
  · exact (e.imagesApart _ b a).elim
  · rw [ht, hv, Option.some.inj (x.symm.trans y)]

theorem uniqueRun {base : Val} {u s t v : Cpu} {events : List Observation} (e : Entry base u records accepted)
    (one : Retires base events s t) (two : Retires base events s v) : t = v := by
  induction one generalizing v with
  | done => cases two; rfl
  | next first _ ih =>
    cases two with
    | next second tail =>
      cases uniqueStep e first second
      exact ih tail


theorem terminationClaim : TerminationClaim := by
  intro base s records accepted e
  obtain ⟨t, run, abi, _⟩ := serial e
  refine ⟨t,run,abi.2.1,beforeReturn e run,fun _ other => uniqueRun e other run,?_⟩
  obtain ⟨a, _, h⟩ := enter e
  have size := copyLength e h
  have scan := scan_length base (partAddress s) 0 accepted records
  simp only [trace, List.length_append]
  rw [show (setupTrace base s).length = 4 by rfl, show (prepareTrace base s).length = 13 by rfl,
    show (returnTrace base s).length = 2 by rfl]
  omega

end Libp2p.QEvDrop.X86_64
