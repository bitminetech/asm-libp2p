import Requirements.SeenDeliveredRISCV64Equal
import Proofs.SeenDeliveredRISCV64Call

namespace Libp2p.SeenDelivered.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchWord patchByte applyPeerWrites view_patch_peer patchWord_byte address_offset region_contains_offset)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)

private theorem endsAt {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

private theorem fetch_injective {x y : Encoding} (same : Encoding.fetchResult x = Encoding.fetchResult y) :
    x = y := by
  cases x <;> cases y <;> simp_all [Encoding.fetchResult]

private theorem deterministic {base stop : Address} {s t : Machine} {trace : List Observation}
    (a : FirstReturn base stop s trace t) {u : Machine} {other : List Observation}
    (b : FirstReturn base stop s other u) : u = t ∧ other = trace := by
  induction a generalizing u other with
  | done _ returned =>
    cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ notReturned => exact False.elim (notReturned returned)
  | next site beforeReturn member pc fetched decoded retired tail ih =>
    cases b with
    | done _ returned => exact False.elim (beforeReturn returned)
    | next alternate _ _ _ fetched' decoded' retired' tail' =>
      have sameEncoding : site.encoding = alternate.encoding := by
        apply fetch_injective
        exact (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      rw [sameEncoding] at decoded retired
      have sameInstr := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      rw [sameInstr] at retired
      have sameState := (EStateM.Result.ok.inj (retired.symm.trans retired')).2
      cases sameState
      obtain ⟨ret, obs⟩ := ih tail'
      refine ⟨ret, ?_⟩
      rw [obs]
      have offsetPC := Option.some.inj (pc.symm.trans ‹_ = some (base + BitVec.ofNat 64 alternate.offset)›)
      simp only [observe, offsetPC, sameEncoding, List.cons.injEq, and_true]
      have equalScalar : site.scalar = alternate.scalar := by
        have first := scalar_at member
        have second := scalar_at ‹alternate ∈ sites›
        rw [sameEncoding, sameInstr] at first
        generalize alternate.encoding = encoding at first second
        cases encoding with
        | compressed word =>
          exact ExecutionResult.ExecuteAs.inj (Option.some.inj (first.symm.trans second))
        | base word => exact first.symm.trans second
      rw [equalScalar]

private theorem retiresBefore {base stop : Address} {s t : Machine} {trace : List Observation}
    (run : FirstReturn base stop s trace t) (o : Observation) (seen : o ∈ trace) : o.pc ≠ stop := by
  induction run with
  | done => simp at seen
  | next _ before _ home _ _ _ _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact fun hit => before (home.trans (congrArg some hit))
    · exact ih later

private theorem traceBound (base output key cursor : Address) (rows : List (BitVec 16)) :
    (scanTrace base output key cursor rows).length ≤ 6 * rows.length + 8 := by
  induction rows generalizing cursor with
  | nil => simp [scanTrace]
  | cons row rows ih =>
    have tail := ih (cursor + 2)
    simp only [scanTrace, List.length_append, List.length_cons, List.length_nil]
    split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

private theorem eventBound (p : Placement) (s : Machine) (base state query output : Address)
    (rows : List (BitVec 16)) :
    (events p s base state query output rows).length ≤ 6 * rows.length + 10 := by
  have bound := traceBound base output (mappedBytes (p.view s) query 8) state rows
  simp only [events, publicTrace, List.length_append, setupTrace, List.length_cons, List.length_nil]
  omega

private theorem fieldSpan (address : Address) (extent offset width : Nat)
    (valid : (⟨address,extent⟩ : Region).Valid) (fits : offset + width ≤ extent) :
    Span ⟨address,extent⟩ (address + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < extent by omega)

private theorem borrowSpan {p : Placement} {s : Machine} {base table query output stop : Address}
    {count : Nat} (entry : Boundary p s base table query output stop count)
    {a : Address} {n : Nat} (borrow : Borrowed table query count a n) :
    Span ⟨table, 2 * capacity⟩ a n ∨ Span ⟨query,16⟩ a n := by
  cases borrow with
  | countWord => exact .inr (fieldSpan query 16 8 8 entry.queryExtent (by decide))
  | key =>
    exact .inr (fun i hi => region_contains_offset _ entry.queryExtent i (by change i < 16; omega))
  | slot i =>
    have bound := (slot_bounds entry.geometry i.isLt).2.1
    exact .inl (fieldSpan table (2 * capacity) (2 * i.val) 2 entry.geometry.tableFits (by omega))

private theorem data_event (base table query output key : Address) (count index : Nat)
    (rows : List (BitVec 16)) (length : index + rows.length = count) :
    ∀ obs ∈ scanTrace base output key (table + BitVec.ofNat 64 (2 * index)) rows,
      ∀ a n, obs.data = some (a,n) →
        Borrowed table query count a n ∨ (a = output ∧ n = 8) := by
  induction rows generalizing index with
  | nil =>
    intro obs seen a n addr
    simp only [scanTrace, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl
    all_goals simp [event] at addr
    exact .inr ⟨addr.1.symm, addr.2.symm⟩
  | cons row rows ih =>
    intro obs seen a n addr
    simp only [scanTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with (rfl | rfl | rfl) | seen
    · simp [event] at addr
    · simp [event] at addr
      obtain ⟨rfl,rfl⟩ := addr
      exact .inl (Borrowed.slot ⟨index, by simp only [List.length_cons] at length; omega⟩)
    · simp [event] at addr
    · split at seen
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with rfl | rfl | rfl | rfl | rfl
        all_goals simp [event] at addr
        exact .inr ⟨addr.1.symm, addr.2.symm⟩
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
        rcases seen with (rfl | rfl | rfl) | tail
        · simp [event] at addr
        · simp [event] at addr
        · simp [event] at addr
        · have advance : table + BitVec.ofNat 64 (2 * index) + (2 : Address) =
              table + BitVec.ofNat 64 (2 * (index + 1)) := by
              simp [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
          rw [advance] at tail
          exact ih (index + 1) (by simp only [List.length_cons] at length; omega) obs tail a n addr

private theorem accesses {p : Placement} {s : Machine} {base table query output stop : Address}
    {rows : List (BitVec 16)} (entry : EntryBoundary p s base table query output stop rows) :
    ∀ obs ∈ events p s base table query output rows, ∀ a n, obs.data = some (a,n) →
      (Borrowed table query rows.length a n ∧
        (Span ⟨table,2 * capacity⟩ a n ∨ Span ⟨query,16⟩ a n)) ∨
      (a = output ∧ n = 8 ∧ Span ⟨output,8⟩ a n) := by
  intro obs seen a n read
  simp only [events, publicTrace, setupTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
  have located : Borrowed table query rows.length a n ∨ (a = output ∧ n = 8) := by
    rcases seen with (rfl | rfl) | scanned
    · simp [event] at read
      obtain ⟨rfl,rfl⟩ := read
      exact .inl .countWord
    · simp [event] at read
      obtain ⟨rfl,rfl⟩ := read
      exact .inl .key
    · apply data_event base table query output (mappedBytes (p.view s) query 8) rows.length 0 rows
        (Nat.zero_add _) obs _ a n read
      simpa using scanned
  rcases located with borrow | ⟨rfl,rfl⟩
  · exact .inl ⟨borrow, borrowSpan entry.native borrow⟩
  · exact .inr ⟨rfl,rfl,fun i hi => region_contains_offset _ entry.native.outputExtent i hi⟩

private theorem outputMatched {p : Placement} {s final : Machine} {base state query output stop word : Address}
    {count : Nat} (entry : Boundary p s base state query output stop count)
    (memory : final.mem = (patchWord s (p.physical output) word).mem) : OutputMatches p final output word := by
  intro i bound
  have byte := patchWord_byte s (p.physical output) word i bound
  rw [← entry.contiguous i bound, ← memory] at byte
  change (final.mem[(p.physical (output + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [byte]
  rfl

private theorem outputPeers {p : Placement} {final : Machine} {output word : Address}
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < 8, p.physical (output + BitVec.ofNat 64 i) ≠ w.1)
    (matched : OutputMatches p final output word) : OutputMatches p (applyPeerWrites final writes) output word := by
  intro i bound
  have bytes : (p.view (applyPeerWrites final writes)).byteAt (output + BitVec.ofNat 64 i) =
      (p.view final).byteAt (output + BitVec.ofNat 64 i) := by
    clear matched
    induction writes generalizing final with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (patchByte final w.1 w.2) rest)).byteAt _ = _
      rw [ih (fun v member => apart v (by simp [member]))]
      exact view_patch_peer p final w.1 _ w.2 (apart w (by simp) i bound)
  exact bytes.trans (matched i bound)

private theorem concurrency : ConcurrencyClaim := by
  intro p s base state query output stop rows entry slots size allowed
  obtain ⟨final, run, stable, status, memory⟩ := call entry.native entry.records
  have scheduled := run.schedule slots size allowed
  have result := outputMatched entry.native memory
  refine ⟨applyPeerWrites final slots.flatten, scheduled, by rw [applyPeerWrites_regs]; exact status, ?_⟩
  apply outputPeers slots.flatten ?_ result
  intro w member i bound
  rw [entry.native.contiguous i bound]
  exact Ne.symm ((allowed w member).2.2.2.1 i bound)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p s base state query output stop rows entry
    obtain ⟨final, run, _, status, memory⟩ := call entry.native entry.records
    exact ⟨final, run.serial, status, outputMatched entry.native memory⟩
  · intro p s base state query output stop rows entry
    obtain ⟨final, run, stable, _, _⟩ := call entry.native entry.records
    exact ⟨final, run.serial, endsAt run.serial, stable.registers⟩
  · intro p s base state query output stop rows entry
    obtain ⟨final, run, _, _, memory⟩ := call entry.native entry.records
    exact ⟨final, run.serial, fun a outside => by rw [memory]; exact patchWord_outside _ _ _ _ outside,
      accesses entry⟩
  · intro p s base state query output stop rows entry
    obtain ⟨final, run, _, _, _⟩ := call entry.native entry.records
    exact ⟨final, run.serial, eventBound _ _ _ _ _ _ _, fun _ _ repeated => deterministic run.serial repeated,
      retiresBefore run.serial⟩
  · exact concurrency
  · intro p s t base state query output stop rows source target key
    obtain ⟨left, before, _⟩ := call source.native source.records
    obtain ⟨right, after, _⟩ := call target.native target.records
    exact ⟨left, right, before.serial, after.serial, by unfold events; rw [key]⟩
  · intro p s base state query output stop rows entry
    obtain ⟨final, run, _, status, memory⟩ := call entry.native entry.records
    exact ⟨final, run.serial, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base state query output stop rows entry
    obtain ⟨final, run, _⟩ := call entry.native entry.records
    exact ⟨final, run.serial, eventBound _ _ _ _ _ _ _⟩
  · intro p s base state query output stop rows entry
    obtain ⟨final, run, stable, _, memory⟩ := call entry.native entry.records
    exact ⟨final, run.serial, stable, memory⟩

end Libp2p.SeenDelivered.RISCV64
