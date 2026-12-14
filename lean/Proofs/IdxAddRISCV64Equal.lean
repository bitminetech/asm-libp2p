import Requirements.IdxAddRISCV64Equal
import Proofs.IdxAddRISCV64Call

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchByte applyPeerWrites view_patch_peer address_offset region_contains_offset)
open Libp2p.MuxRst.RISCV64 (patchU32 patchU32_outside)
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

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

private theorem eventBound (base state query : Address) (q : Request) (cells : Cells) :
    (publicTrace base state query q cells).length ≤ 8 * q.slots + 649 := by
  have len (n : Nat) : (roundsTrace base n).length = 10 * n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [roundsTrace, List.length_append, ih]
      change 10 + _ = _
      omega
  have bound (path : List Nat) :
      (probeTrace base state q.slots path).length ≤ 8 * path.length := by
    induction path with
    | nil => simp [probeTrace]
    | cons i rest ih =>
      have step : (nextTrace base q.slots i).length ≤ 4 := by
        unfold nextTrace
        split <;> simp
      rw [probeTrace]
      split <;> simp only [checkTrace, List.length_append, List.length_cons, List.length_nil] <;> omega
  have visitsBound := visits_length q cells
  have check := bound (visits q cells)
  simp only [publicTrace, setupTrace, exitTrace, List.length_append, List.length_cons, List.length_nil, len]
  omega

private theorem fieldSpan (address : Address) (extent offset width : Nat)
    (valid : (⟨address,extent⟩ : Region).Valid) (fits : offset + width ≤ extent) :
    Span ⟨address,extent⟩ (address + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < extent by omega)

private theorem borrowSpan {p : Placement} {s : Machine} {base state query output stop : Address}
    {count : Nat} (entry : Boundary p s base state query output stop count)
    {a : Address} {n : Nat} (loan : Borrowed state query count a n) :
    Span ⟨state,count*4⟩ a n ∨ Span ⟨query,24⟩ a n := by
  cases loan with
  | slots => exact .inr (fun i hi => region_contains_offset _ entry.queryExtent i (show i < 24 by omega))
  | hash => exact .inr (fieldSpan _ _ 8 _ entry.queryExtent (by decide))
  | entry => exact .inr (fieldSpan _ _ 16 _ entry.queryExtent (by decide))
  | cell i => exact .inl (fieldSpan _ _ (i.val*4) _ entry.stateExtent (by omega))

private theorem roundData (base : Address) (n : Nat) :
    ∀ o ∈ roundsTrace base n, o.data = none := by
  induction n with
  | zero => simp [roundsTrace]
  | succ n ih =>
    intro o seen
    rw [roundsTrace] at seen
    rcases List.mem_append.mp seen with first | rest
    · simp [roundTrace] at first
      rcases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact ih o rest

private theorem scanData {base state query a : Address} {count n i found : Nat}
    {cells : Cells} {path : List Nat} (search : Search count cells i path found) (o : Observation)
    (seen : o ∈ probeTrace base state count path) (data : o.data = some (a,n)) :
    Borrowed state query count a n := by
  have check (j : Nat) (bound : j < count) (hit : o ∈ checkTrace base state j) :
      Borrowed state query count a n := by
    simp [checkTrace] at hit
    rcases hit with rfl | rfl | rfl | rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .cell ⟨j,bound⟩
  induction search with
  | @vacant j bound empty =>
    rw [probeTrace, if_pos rfl, List.append_nil] at seen
    exact check _ bound seen
  | @occupied j rest k bound busy tail ih =>
    have ne : rest ≠ [] := by cases tail <;> simp
    rw [probeTrace, if_neg ne] at seen
    rcases List.mem_append.mp seen with first | other
    · exact check _ bound first
    rcases List.mem_append.mp other with next | later
    · unfold nextTrace at next
      split at next <;> simp at next
      · rcases next with rfl | rfl <;> contradiction
      · rcases next with rfl | rfl | rfl | rfl <;> contradiction
    · exact ih later

private theorem accesses {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} {cells : Cells} (entry : EntryBoundary p s base state query stop q cells)
    (o : Observation) (seen : o ∈ publicTrace base state query q cells)
    (a : Address) (n : Nat) (data : o.data = some (a,n)) :
    (Borrowed state query q.slots a n ∧ (Span ⟨state,q.slots * 4⟩ a n ∨ Span ⟨query,24⟩ a n)) ∨
      (a = resultAt state q cells ∧ n = 4 ∧ Span ⟨resultAt state q cells,4⟩ a n) := by
  unfold publicTrace at seen
  rcases List.mem_append.mp seen with setup | rest
  · left
    suffices h : Borrowed state query q.slots a n from ⟨h, borrowSpan entry.selected h⟩
    simp [setupTrace] at setup
    rcases setup with rfl | rfl | rfl | rfl | rfl <;> simp [event] at data
    · obtain ⟨rfl,rfl⟩ := data; exact .hash
    · obtain ⟨rfl,rfl⟩ := data; exact .entry
    · obtain ⟨rfl,rfl⟩ := data; exact .slots
  rcases List.mem_append.mp rest with rounds | later
  · rw [roundData _ _ _ rounds] at data
    contradiction
  rcases List.mem_append.mp later with inc | last
  · rw [List.mem_singleton.mp inc] at data
    contradiction
  rcases List.mem_append.mp last with scan | exit
  · have h := scanData (query := query) entry.inputs.valid.search o scan data
    exact .inl ⟨h,borrowSpan entry.selected h⟩
  · simp [exitTrace] at exit
    rcases exit with rfl | rfl | rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨rfl, rfl, fun _ inside => region_contains_offset _ entry.selected.outputExtent _ inside⟩

theorem patchU32_byte (s : Machine) (physical : Address) (value : BitVec 32) (i : Nat) (bound : i < 4) :
    (patchU32 s physical value).mem[(physical + BitVec.ofNat 64 i).toNat]? =
      some ((value >>> (8 * i)).setWidth 8) := by
  have range : List.range 4 = [0, 1, 2, 3] := rfl
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp only [patchU32, range, List.foldl_cons, List.foldl_nil, patchByte, Std.ExtHashMap.getElem?_insert]
  all_goals simp only [beq_iff_eq, BitVec.toNat_inj, BitVec.add_right_inj, reduceCtorEq, if_false, if_true, Nat.reduceMul, BitVec.ushiftRight_zero]
  all_goals simp

private theorem outputMatched {p : Placement} {s final : Machine} {base state query output stop : Address} {word : BitVec 32}
    {count : Nat} (entry : Boundary p s base state query output stop count)
    (memory : final.mem = (patchU32 s (p.physical output) word).mem) : OutputMatches p final output word := by
  intro i bound
  have byte := patchU32_byte s (p.physical output) word i bound
  rw [← entry.contiguous i bound, ← memory] at byte
  change (final.mem[(p.physical (output + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [byte]
  rfl

private theorem outputPeers {p : Placement} {final : Machine} {output : Address} {word : BitVec 32}
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < 4, p.physical (output + BitVec.ofNat 64 i) ≠ w.1)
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
  intro p s base state query stop q cells entry slots size allowed
  obtain ⟨final, run, stable, status, memory⟩ := call entry
  have scheduled := run.schedule slots size allowed
  have result := outputMatched entry.selected memory
  refine ⟨applyPeerWrites final slots.flatten, scheduled, by rw [applyPeerWrites_regs]; exact status, ?_⟩
  apply outputPeers slots.flatten ?_ result
  intro w member i bound
  rw [entry.selected.contiguous i bound]
  exact Ne.symm ((allowed w member).2.2.2.1 i bound)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p s base state query stop q cells entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, outputMatched entry.selected memory⟩
  · intro p s base state query stop q cells entry
    obtain ⟨final, run, stable, _, _⟩ := call entry
    exact ⟨final, run.serial, endsAt run.serial, stable.registers⟩
  · intro p s base state query stop q cells entry
    obtain ⟨final, run, _, _, memory⟩ := call entry
    exact ⟨final, run.serial, fun a outside => by rw [memory]; exact patchU32_outside _ _ _ _ outside,
      accesses entry⟩
  · intro p s base state query stop q cells entry
    obtain ⟨final, run, _, _, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _ _, fun _ _ repeated => deterministic run.serial repeated,
      retiresBefore run.serial⟩
  · exact concurrency
  · intro p s t base state query stop q cells source target
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    exact ⟨left, right, before.serial, after.serial, fun _ _ h k =>
      (deterministic before.serial h).2.trans (deterministic after.serial k).2.symm⟩
  · intro p s base state query stop q cells entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base state query stop q cells entry
    obtain ⟨final, run, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _ _⟩
  · intro p s base state query stop q cells entry
    obtain ⟨final, run, stable, _, memory⟩ := call entry
    exact ⟨final, run.serial, stable, memory⟩

end Libp2p.IdxAdd.RISCV64
