import Requirements.MuxFindRISCV64Equal
import Proofs.MuxFindRISCV64Call

namespace Libp2p.MuxFind.RISCV64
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
    (publicTrace base state query out q).length ≤ 11 * q.chain.length + 11 := by
  have len : (loopTrace base state q q.chain).length ≤ 11 * q.chain.length + 2 :=
    scan_bound state q [event base 6,event base 17] (idTrace base) (sideTrace base)
      (nextTrace base) 11 (fun _ => Nat.le_refl _) q.chain
  simp only [publicTrace,headerTrace,exitTrace,List.length_append,List.length_cons,List.length_nil]
  omega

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
    (Borrowed q state query a n ∧ (Span ⟨state,q.extent⟩ a n ∨ Span ⟨query,24⟩ a n)) ∨
      ((a = out ∧ n = 8) ∧ Span ⟨out,8⟩ a n) := by
  rcases List.mem_append.mp seen with first|last
  · rcases List.mem_append.mp first with pre|loop
    · have size := header_fits entry.valid
      simp [headerTrace] at pre
      rcases pre with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
      all_goals obtain ⟨rfl,rfl⟩ := data
      · exact .inl ⟨.header,.inl (fieldSpan state _ 1312 8 entry.stateExtent (by omega))⟩
      · exact .inl ⟨.head,.inr (by simpa using fieldSpan query _ 0 8 entry.queryExtent (by decide))⟩
      · exact .inl ⟨.id,.inr (fieldSpan query _ 8 8 entry.queryExtent (by decide))⟩
      · exact .inl ⟨.side,.inr (fieldSpan query _ 16 8 entry.queryExtent (by decide))⟩
    · unfold loopTrace at loop
      rcases scan_mem loop with nil|⟨e,inside,row⟩
      · simp at nil
        rcases nil with rfl|rfl <;> simp [event] at data
      have bound := (slot_bound entry.valid inside).2.2
      simp at row
      rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
      all_goals obtain ⟨rfl,rfl⟩ := data
      all_goals refine .inl ⟨.stream e inside _ (by decide),.inl ?_⟩
      all_goals unfold record location
      · simpa [BitVec.ofNat_add,BitVec.add_assoc] using
          fieldSpan state _ (offset q e + 16) 8 entry.stateExtent (by omega)
      · simpa [BitVec.ofNat_add,BitVec.add_assoc] using
          fieldSpan state _ (offset q e + 24) 8 entry.stateExtent (by omega)
      · simpa [BitVec.ofNat_add,BitVec.add_assoc] using
          fieldSpan state _ (offset q e + 112) 8 entry.stateExtent (by omega)
  · simp [exitTrace] at last
    rcases last with rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨⟨rfl,rfl⟩,by simpa using fieldSpan _ _ 0 8 entry.outExtent (by decide)⟩

private theorem outsideMemory {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (a : Address)
    (outside : ∀ i < 8, a ≠ p.physical (out + BitVec.ofNat 64 i)) :
    (expected p s out q).mem[a.toNat]? = s.mem[a.toNat]? := by
  apply patchWord_outside
  intro j bound
  rw [← entry.contiguous j bound]
  exact outside j bound

private theorem concurrency : ConcurrencyClaim := by
  intro p s base state query out stop q entry slots size allowed
  obtain ⟨final, run, stable, code, memory⟩ := call entry
  have scheduled := run.schedule slots size allowed
  refine ⟨applyPeerWrites final slots.flatten, scheduled, by rw [applyPeerWrites_regs]; exact code, ?_⟩
  intro i bound
  have keep (t : Machine) (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe p base state query out stop q w.1) :
      (p.view (applyPeerWrites t writes)).byteAt (out + BitVec.ofNat 64 i) =
      (p.view t).byteAt (out + BitVec.ofNat 64 i) := by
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
    exact ⟨final, run.serial, status, memory, outcome entry.valid⟩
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
    simp only [publicTrace,loopTrace,scan_same _ layout]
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

end Libp2p.MuxFind.RISCV64
