import Requirements.PeerReleaseRISCV64Equal
import Proofs.PeerReleaseRISCV64Call

namespace Libp2p.PeerRelease.RISCV64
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

private theorem eventBound (base state query out : Address) (q : Request) :
    (publicTrace base state query out q).length ≤ 5 * q.count + 6 := by
  have len (i n : Nat) : (loopTrace base query i n).length = 5*n+3 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [loopTrace, List.length_append, ih]
      change 5 + _ = _
      omega
  dsimp only [publicTrace, headerTrace]
  simp only [List.length_append, List.length_cons,
    List.length_nil, len] <;> omega

private theorem fieldSpan (address : Address) (extent offset width : Nat)
    (valid : (⟨address,extent⟩ : Region).Valid) (fits : offset + width ≤ extent) :
    Span ⟨address,extent⟩ (address + BitVec.ofNat 64 offset) width := by
  intro i inside
  rw [address_offset]
  exact region_contains_offset _ valid _ (show offset + i < extent by omega)

private theorem accesses {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q)
    (o : Observation) (seen : o ∈ publicTrace base state query out q) (a : Address) (n : Nat)
    (data : o.data = some (a,n)) :
    (Borrowed q state query a n ∧ Span ⟨state,8⟩ a n) ∨
      (a = out + 4 ∧ n = 4 ∧ Span ⟨out,184⟩ a n) ∨
      (n = 8 ∧ Span ⟨query,q.span⟩ a n) := by
  rcases List.mem_append.mp seen with head|tail
  · simp [headerTrace] at head
    rcases head with rfl|rfl|rfl <;> simp [event] at data
    all_goals obtain ⟨rfl,rfl⟩ := data
    · exact .inl ⟨.count,fun j h => region_contains_offset _ entry.stateExtent _ h⟩
    · exact .inr (.inl ⟨rfl,rfl,fieldSpan _ _ 4 4 entry.outExtent (by decide)⟩)
  · right; right
    have body (i k : Nat) (left : i + k = q.count)
        (member : o ∈ loopTrace base query i k) :
        n = 8 ∧ Span ⟨query,q.span⟩ a n := by
      induction k generalizing i with
      | zero =>
        simp [loopTrace] at member
        rcases member with rfl|rfl|rfl <;> simp [event] at data
      | succ k ih =>
        rcases List.mem_append.mp member with now|later
        · simp at now
          rcases now with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
          obtain ⟨rfl,rfl⟩ := data
          exact ⟨rfl,fieldSpan _ _ (i*8) _ entry.queryExtent (by unfold Request.span; omega)⟩
        · exact ih (i+1) (by omega) later
    exact body 0 _ (Nat.zero_add _) tail

private theorem outsideMemory {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (a : Address)
    (outside : ∀ x, Touched q query out x → a ≠ p.physical x) :
    (expected p s query out q).mem[a.toNat]? = s.mem[a.toNat]? := by
  have body (m : Machine) (i n : Nat) (left : i + n = q.count) :
      (clear (store p) query i m n).mem[a.toNat]? = m.mem[a.toNat]? := by
    induction n generalizing i m with
    | zero => rfl
    | succ n ih =>
      rw [clear, ih _ (i+1) (by omega)]
      apply patchWord_outside
      intro j bound
      rw [← entry.contiguous i (by omega) j bound]
      exact outside _ (.inr ⟨i * 8 + j, by unfold Request.span; omega, by
        simp [cell,displacement,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  rw [expected, reference, body _ 0 _ (Nat.zero_add _)]
  apply MuxRst.RISCV64.patchU32_outside
  intro j bound
  rw [← entry.stateContiguous j bound]
  exact outside _ (.inl ⟨j,bound,rfl⟩)

private theorem concurrency : ConcurrencyClaim := by
  intro p s base state query out stop q entry slots size allowed
  obtain ⟨final, run, stable, code, memory⟩ := call entry
  have scheduled := run.schedule slots size allowed
  refine ⟨applyPeerWrites final slots.flatten, scheduled, by rw [applyPeerWrites_regs]; exact code, ?_⟩
  intro i bound
  have keep (t : Machine) (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe p base state query out stop q w.1) :
      (p.view (applyPeerWrites t writes)).byteAt i =
      (p.view t).byteAt i := by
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
  · intro p s base state query out stop q entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, memory, bounds entry.valid⟩
  · intro p s base state query out stop q entry
    obtain ⟨final, run, stable, _, _⟩ := call entry
    exact ⟨final, run.serial, endsAt run.serial, stable.registers⟩
  · intro p s base state query out stop q entry
    obtain ⟨final, run, _, _, memory⟩ := call entry
    exact ⟨final, run.serial, fun a outside => by rw [memory]; exact outsideMemory entry a outside,
      accesses entry⟩
  · intro p s base state query out stop q entry
    obtain ⟨final, run, _, _, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _ _, fun _ _ repeated => deterministic run.serial repeated,
      retiresBefore run.serial⟩
  · exact concurrency
  · intro p s t base state query out stop q r source target layout
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before.serial, after.serial, ?_⟩
    intro a b h k
    rw [(deterministic before.serial h).2, (deterministic after.serial k).2]
    have same : q = r := by cases q; cases r; simp_all only [SameLayout]
    rw [same]
  · intro p s base state query out stop q entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base state query out stop q entry
    obtain ⟨final, run, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _ _⟩
  · intro p s base state query out stop q entry
    obtain ⟨final, run, stable, _, memory⟩ := call entry
    exact ⟨final, run.serial, stable, memory⟩

end Libp2p.PeerRelease.RISCV64
