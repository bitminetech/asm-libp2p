import Requirements.PeerOtherRISCV64Equal
import Proofs.PeerOtherRISCV64Call

namespace Libp2p.PeerOther.RISCV64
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

private theorem traceBound (base state key : Address) (excluded cursor : Nat) (rows : List Entry) :
    (scanTrace base state key excluded cursor rows).length ≤ 11 * rows.length + 2 := by
  induction rows generalizing cursor with
  | nil => simp [scanTrace]
  | cons row rows ih =>
    have tail := ih (cursor + stride)
    simp only [scanTrace, List.length_cons]
    split
    · simp [retryTrace]; omega
    · split
      · simp [retryTrace, checkedTrace]; omega
      · split
        · simp [retryTrace, checkedTrace]; omega
        · simp [checkedTrace]; omega

private theorem eventBound (p : Placement) (s : Machine) (base state query output : Address)
    (table excluded : Nat) (rows : List Entry) :
    (events p s base state query output table excluded rows).length ≤ 11 * rows.length + 10 := by
  have loop := traceBound base state (mappedBytes (p.view s) query 8) excluded table rows
  simp only [events, publicTrace, List.length_append, setupTrace, exitTrace, List.length_cons, List.length_nil]
  omega

private theorem fieldSpan (address : Address) (extent offset width : Nat)
    (valid : (⟨address,extent⟩ : Region).Valid) (fits : offset + width ≤ extent) :
    Span ⟨address,extent⟩ (address + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < extent by omega)

private theorem borrowSpan {p : Placement} {s : Machine} {base state query output stop : Address}
    {extent table count : Nat} (entry : Boundary p s base state query output stop extent table count)
    {a : Address} {n : Nat} (borrow : Borrowed state query table count a n) :
    Span ⟨state,extent⟩ a n ∨ Span ⟨query,16⟩ a n := by
  have stateValid : (⟨state,extent⟩ : Region).Valid := Nat.le_of_lt entry.geometry.endFits
  have stateHeader : 2008 ≤ extent := by
    have header : 2008 ≤ table := entry.geometry.headerFits
    have tableFit := entry.geometry.tableFits
    omega
  cases borrow with
  | offset => exact .inl (fieldSpan state extent 1296 8 stateValid (by omega))
  | count => exact .inl (fieldSpan state extent 1304 8 stateValid (by omega))
  | key =>
    apply Or.inr
    intro i fit
    exact region_contains_offset _ entry.queryExtent _ (show i < 16 by omega)
  | excluded => exact .inr (fieldSpan query 16 8 8 entry.queryExtent (by decide))
  | phase i =>
    have fit := (record_bounds entry.geometry i.isLt).2.2.1
    exact .inl (fieldSpan state extent (table + i.val * stride + 4) 4 stateValid (by omega))
  | peer i =>
    have fit := (record_bounds entry.geometry i.isLt).2.2.1
    exact .inl (fieldSpan state extent (table + i.val * stride + 16) 8 stateValid (by omega))

private theorem checkedData {base state query : Address} {table count : Nat} (index : Fin count)
    (opened samePeer : Bool) {o : Observation} {a : Address} {n : Nat}
    (seen : o ∈ checkedTrace base (state + BitVec.ofNat 64 (table + index.val * stride)) opened samePeer)
    (data : o.data = some (a,n)) : Borrowed state query table count a n := by
  let address := state + BitVec.ofNat 64 (table + index.val * stride)
  have listed : o ∈ [event base 7, event base 8 (some (address+4#64,4)), event base 9,
      event base 10 (some (address+16#64,8)), event base 11, event base 12] := by
    cases opened <;> cases samePeer <;> simp [checkedTrace, address] at seen ⊢ <;> grind
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [event] at data
  · obtain ⟨rfl,rfl⟩ := data
    change Borrowed state query table count
      (state + BitVec.ofNat 64 (table + index.val * stride) + BitVec.ofNat 64 4) 4
    rw [address_offset]
    exact .phase index
  · obtain ⟨rfl,rfl⟩ := data
    change Borrowed state query table count
      (state + BitVec.ofNat 64 (table + index.val * stride) + BitVec.ofNat 64 16) 8
    rw [address_offset]
    exact .peer index

private theorem scanData {base state query key : Address} {table count excluded : Nat} (rows : List Entry)
    (index : Nat) (layout : index + rows.length = count) {o : Observation} {a : Address} {n : Nat}
    (seen : o ∈ scanTrace base state key excluded (table + index * stride) rows)
    (data : o.data = some (a,n)) : Borrowed state query table count a n := by
  induction rows generalizing index with
  | nil =>
    simp [scanTrace] at seen
    rcases seen with rfl | rfl <;> simp [event] at data
  | cons row rows ih =>
    have indexBound : index < count := by simp only [List.length_cons] at layout; omega
    have next : index+1+rows.length = count := by simp only [List.length_cons] at layout; omega
    have step : table + index * stride + stride = table + (index+1) * stride := by
      simp [Nat.add_mul, Nat.add_assoc]
    let cursor := table + index * stride
    let rest := retryTrace base ++ scanTrace base state key excluded (cursor+stride) rows
    have later (h : o ∈ rest) : Borrowed state query table count a n := by
      rcases List.mem_append.mp h with back | nextSeen
      · simp [retryTrace] at back
        rcases back with rfl | rfl | rfl <;> simp [event] at data
      · change o ∈ scanTrace base state key excluded (table + index * stride + stride) rows at nextSeen
        rw [step] at nextSeen
        exact ih (index+1) next nextSeen
    have head (h : o ∈ [event base 5, event base 6]) : Borrowed state query table count a n := by
      simp at h
      rcases h with rfl | rfl <;> simp [event] at data
    have checked (openPhase samePeer : Bool)
        (h : o ∈ checkedTrace base (state + BitVec.ofNat 64 cursor) openPhase samePeer) :=
      checkedData (query := query) ⟨index,indexBound⟩ openPhase samePeer h data
    unfold scanTrace at seen
    dsimp only at seen
    split at seen
    · exact (List.mem_append.mp seen).elim head later
    · split at seen
      · exact (List.mem_append.mp seen).elim head (fun h => (List.mem_append.mp h).elim (checked false false) later)
      · split at seen
        · exact (List.mem_append.mp seen).elim head (fun h => (List.mem_append.mp h).elim (checked true false) later)
        · exact (List.mem_append.mp seen).elim head (checked true true)


private theorem accesses {p : Placement} {s : Machine} {base state query output stop : Address}
    {extent table excluded : Nat} {rows : List Entry}
    (entry : EntryBoundary p s base state query output stop extent table excluded rows)
    (o : Observation) (seen : o ∈ events p s base state query output table excluded rows)
    (a : Address) (n : Nat) (data : o.data = some (a,n)) :
    (Borrowed state query table rows.length a n ∧ (Span ⟨state,extent⟩ a n ∨ Span ⟨query,16⟩ a n)) ∨
      (a = output ∧ n = 8 ∧ Span ⟨output,8⟩ a n) := by
  have input (b : Borrowed state query table rows.length a n) :
      (Borrowed state query table rows.length a n ∧ (Span ⟨state,extent⟩ a n ∨ Span ⟨query,16⟩ a n)) ∨
        (a = output ∧ n = 8 ∧ Span ⟨output,8⟩ a n) :=
    .inl ⟨b, borrowSpan entry.native b⟩
  unfold events publicTrace at seen
  rcases List.mem_append.mp seen with earlier | final
  · rcases List.mem_append.mp earlier with setup | loop
    · simp [setupTrace] at setup
      rcases setup with rfl | rfl | rfl | rfl | rfl
      all_goals simp [event] at data
      · obtain ⟨rfl,rfl⟩ := data; exact input .offset
      · obtain ⟨rfl,rfl⟩ := data; exact input .count
      · obtain ⟨rfl,rfl⟩ := data; exact input .key
      · obtain ⟨rfl,rfl⟩ := data; exact input .excluded
    · apply input
      exact scanData rows 0 (Nat.zero_add _) (by simpa using loop) data
  · simp [exitTrace] at final
    rcases final with rfl | rfl | rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨rfl, rfl, fun _ inside => region_contains_offset _ entry.native.outputExtent _ inside⟩

private theorem outputMatched {p : Placement} {s final : Machine} {base state query output stop word : Address}
    {extent table count : Nat} (entry : Boundary p s base state query output stop extent table count)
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
  intro p s base state query output stop extent table exclude rows entry slots size allowed
  obtain ⟨final, run, stable, status, memory⟩ := call entry.native entry.records entry.excludedSlot
  have scheduled := run.schedule slots size allowed
  have result := outputMatched entry.native memory
  refine ⟨applyPeerWrites final slots.flatten, scheduled, by rw [applyPeerWrites_regs]; exact status, ?_⟩
  apply outputPeers slots.flatten ?_ result
  intro w member i bound
  rw [entry.native.contiguous i bound]
  exact Ne.symm ((allowed w member).2.2.2.1 i bound)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p s base state query output stop extent table exclude rows entry
    obtain ⟨final, run, _, status, memory⟩ := call entry.native entry.records entry.excludedSlot
    exact ⟨final, run.serial, status, outputMatched entry.native memory⟩
  · intro p s base state query output stop extent table exclude rows entry
    obtain ⟨final, run, stable, _, _⟩ := call entry.native entry.records entry.excludedSlot
    exact ⟨final, run.serial, endsAt run.serial, stable.registers⟩
  · intro p s base state query output stop extent table exclude rows entry
    obtain ⟨final, run, _, _, memory⟩ := call entry.native entry.records entry.excludedSlot
    exact ⟨final, run.serial, fun a outside => by rw [memory]; exact patchWord_outside _ _ _ _ outside,
      accesses entry⟩
  · intro p s base state query output stop extent table exclude rows entry
    obtain ⟨final, run, _, _, _⟩ := call entry.native entry.records entry.excludedSlot
    exact ⟨final, run.serial, eventBound _ _ _ _ _ _ _ _ _, fun _ _ repeated => deterministic run.serial repeated,
      retiresBefore run.serial⟩
  · exact concurrency
  · intro p s t base state query output stop extent table exclude rows source target key
    obtain ⟨left, before, _⟩ := call source.native source.records source.excludedSlot
    obtain ⟨right, after, _⟩ := call target.native target.records target.excludedSlot
    exact ⟨left, right, before.serial, after.serial, by unfold events; rw [key]⟩
  · intro p s base state query output stop extent table exclude rows entry
    obtain ⟨final, run, _, status, memory⟩ := call entry.native entry.records entry.excludedSlot
    exact ⟨final, run.serial, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base state query output stop extent table exclude rows entry
    obtain ⟨final, run, _⟩ := call entry.native entry.records entry.excludedSlot
    exact ⟨final, run.serial, eventBound _ _ _ _ _ _ _ _ _⟩
  · intro p s base state query output stop extent table exclude rows entry
    obtain ⟨final, run, stable, _, memory⟩ := call entry.native entry.records entry.excludedSlot
    exact ⟨final, run.serial, stable, memory⟩

end Libp2p.PeerOther.RISCV64
