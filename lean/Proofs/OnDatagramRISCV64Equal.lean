import Requirements.OnDatagramRISCV64Equal
import Proofs.OnDatagramRISCV64Call

namespace Libp2p.OnDatagram.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchByte applyPeerWrites view_patch_peer address_offset region_contains_offset)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)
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

private theorem eventBound (base state query : Address) (q : Request) :
    (publicTrace base state query q).length ≤ 7 * q.words + 17 := by
  have len (p : Address) (i n : Nat) : (loopTrace base query p i n).length = 7*n+3 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [loopTrace, List.length_append, ih]
      change 7 + _ = _
      omega
  dsimp only [publicTrace]
  split <;> simp only [checkTrace, headerTrace, List.length_append, List.length_cons,
    List.length_nil, len] <;> omega

private theorem fieldSpan (address : Address) (extent offset width : Nat)
    (valid : (⟨address,extent⟩ : Region).Valid) (fits : offset + width ≤ extent) :
    Span ⟨address,extent⟩ (address + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < extent by omega)

private theorem accesses {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query stop q)
    (o : Observation) (seen : o ∈ publicTrace base state query q) (a : Address) (n : Nat)
    (data : o.data = some (a,n)) :
    (Borrowed q state query a n ∧ (Span ⟨state,q.extent⟩ a n ∨ Span ⟨query,q.length⟩ a n)) ∨
    (Fits q ∧ Target state q a ∧ n = 8 ∧ Span ⟨state,q.extent⟩ a n) := by
  have cap : 24 ≤ q.extent := by
    have h := entry.valid.header
    have b := entry.valid.within
    unfold Request.cursor at b
    omega
  have output (ok : Fits q) {a : Address} (target : Target state q a) :
      Fits q ∧ Target state q a ∧ (8:Nat) = 8 ∧ Span ⟨state,q.extent⟩ a 8 := by
    obtain ⟨off, fits, eq⟩ := bounded entry.valid ok target
    exact ⟨ok, target, rfl, eq.symm ▸ fieldSpan state _ off _ entry.stateExtent fits⟩
  dsimp only [publicTrace] at seen
  rcases List.mem_append.mp seen with first|rest
  · simp [checkTrace] at first
    rcases first with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    all_goals obtain ⟨rfl,rfl⟩ := data
    · exact .inl ⟨.extent,.inl (fun j h => region_contains_offset _ entry.stateExtent _ (by change j < q.extent; omega))⟩
    · exact .inl ⟨.offset,.inl (fieldSpan _ _ 8 _ entry.stateExtent (by omega))⟩
    · exact .inl ⟨.count,.inl (fieldSpan _ _ 16 _ entry.stateExtent cap)⟩
    · exact .inl ⟨.size,.inr (fun j h => region_contains_offset _ entry.queryExtent _ (by change j < q.length; unfold Request.length; omega))⟩
  split at rest
  next ok =>
    rcases List.mem_append.mp rest with head|tail
    · right
      simp [headerTrace] at head
      rcases head with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
      all_goals obtain ⟨rfl,rfl⟩ := data
      · exact output ok .count
      · exact output ok .size
      · exact output ok .kind
    have body (i k : Nat) (left : i+k = q.words)
        (member : o ∈ loopTrace base query (dest state q) i k) :
        (Borrowed q state query a n ∧ (Span ⟨state,q.extent⟩ a n ∨ Span ⟨query,q.length⟩ a n)) ∨
        Fits q ∧ Target state q a ∧ n = 8 ∧ Span ⟨state,q.extent⟩ a n := by
      induction k generalizing i with
      | zero =>
        simp [loopTrace] at member
        rcases member with rfl|rfl|rfl <;> simp [event] at data
      | succ k ih =>
        rcases List.mem_append.mp member with now|later
        · simp at now
          rcases now with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
          all_goals obtain ⟨rfl,rfl⟩ := data
          · exact .inl ⟨.body i (by omega),.inr (fieldSpan _ _ (16 + i * 8) _
              entry.queryExtent (body_inside (by omega : i < q.words)))⟩
          · exact .inr (output ok (.body i (by omega)))
        · exact ih (i+1) (by omega) later
    exact body 0 _ (Nat.zero_add _) tail
  next =>
    simp at rest
    rcases rest with rfl|rfl <;> simp [event] at data

private theorem outsideMemory {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query stop q) (a : Address)
    (outside : ∀ i < q.extent, a ≠ p.physical (state + BitVec.ofNat 64 i)) :
    (expected p s state q).mem[a.toNat]? = s.mem[a.toNat]? := by
  unfold expected
  apply append_invariant (m := s) (P := fun m : Machine => m.mem[a.toNat]? = s.mem[a.toNat]?) rfl
  intro m ptr v before ok target
  refine (patchWord_outside m (p.physical ptr) v a ?_).trans before
  intro j bound
  rw [← entry.contiguous ok _ target j bound]
  obtain ⟨off,fit,rfl⟩ := bounded entry.valid ok target
  rw [address_offset]
  exact outside _ (by omega)

private theorem concurrency : ConcurrencyClaim := by
  intro p s base state query stop q entry slots size allowed
  obtain ⟨final, run, stable, code, memory⟩ := call entry
  have scheduled := run.schedule slots size allowed
  refine ⟨applyPeerWrites final slots.flatten, scheduled, by rw [applyPeerWrites_regs]; exact code, ?_⟩
  intro i bound
  have keep (t : Machine) (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe p base state query stop q w.1) :
      (p.view (applyPeerWrites t writes)).byteAt (state + BitVec.ofNat 64 i) =
      (p.view t).byteAt (state + BitVec.ofNat 64 i) := by
    induction writes generalizing t with
    | nil => rfl
    | cons w rest ih =>
      change (p.view (applyPeerWrites (patchByte t w.1 w.2) rest)).byteAt _ = _
      rw [ih _ (fun v member => safe v (by simp [member]))]
      exact view_patch_peer p t w.1 _ w.2 ((safe w List.mem_cons_self).2.2.2.2.2 i bound)
  rw [keep _ _ allowed]
  simp only [Placement.view, memory]

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro p s base state query stop q entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, memory, capacity entry.valid⟩
  · intro p s base state query stop q entry
    obtain ⟨final, run, stable, _, _⟩ := call entry
    exact ⟨final, run.serial, endsAt run.serial, stable.registers⟩
  · intro p s base state query stop q entry
    obtain ⟨final, run, _, _, memory⟩ := call entry
    exact ⟨final, run.serial, fun a outside => by rw [memory]; exact outsideMemory entry a outside,
      accesses entry⟩
  · intro p s base state query stop q entry
    obtain ⟨final, run, _, _, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _, fun _ _ repeated => deterministic run.serial repeated,
      retiresBefore run.serial⟩
  · exact concurrency
  · intro p s t base state query stop q r source target layout
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before.serial, after.serial, ?_⟩
    intro a b h k
    rw [(deterministic before.serial h).2, (deterministic after.serial k).2]
    obtain ⟨e,o,c,w⟩ := layout
    simp only [publicTrace,dest,Fits,Request.length,Request.cursor,Request.room,e,o,c,w]
  · intro p s base state query stop q entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base state query stop q entry
    obtain ⟨final, run, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _⟩
  · intro p s base state query stop q entry
    obtain ⟨final, run, stable, _, memory⟩ := call entry
    exact ⟨final, run.serial, stable, memory⟩

end Libp2p.OnDatagram.RISCV64
