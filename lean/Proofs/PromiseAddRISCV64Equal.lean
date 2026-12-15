import Requirements.PromiseAddRISCV64Equal
import Proofs.PromiseAddRISCV64Call

namespace Libp2p.PromiseAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64
  (patchByte applyPeerWrites view_patch_peer address_offset region_contains_offset)
open Libp2p.ShellPollSet.RISCV64 (patchWord_outside)
set_option maxRecDepth 4500
set_option maxHeartbeats 5100000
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

private theorem eventBound (base state query : Address) (q : Request) (v : Valid q) :
    (publicTrace base state query q).length ≤ 6 * capacity + 23 := by
  have len (row : Address) (flags : List Bool) :
      (loopTrace base state row flags).length ≤ 6 * flags.length + 21 := by
    induction flags generalizing row with
    | nil => simp [loopTrace, scan]
    | cons flag rest ih =>
      have h := ih (row + 56)
      cases flag <;> simp only [loopTrace, scan, List.length_append, List.length_cons,
        List.length_nil, Bool.false_eq_true, ↓reduceIte, foundTrace] at h ⊢ <;> omega
  have h := len query (slots q)
  have size : (slots q).length = capacity := by simp [slots,v.2.2.2]
  rw [size] at h
  simp only [publicTrace, List.length_append,List.length_cons,List.length_nil]
  omega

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
    (Borrowed q state query a n ∧ (Span ⟨state,64⟩ a n ∨ Span ⟨query,tableBytes⟩ a n)) ∨
    (n = 8 ∧ Span ⟨query,tableBytes⟩ a n) := by
  have slot (row : Address) (inside : InTable query row) (d : Nat) (hd : d ≤ 48) :
      Span ⟨query,tableBytes⟩ (row + BitVec.ofNat 64 d) 8 := by
    intro j hj
    obtain ⟨idx,h,eq⟩ := fits inside hd hj
    rw [eq]
    exact region_contains_offset _ entry.queryExtent idx h
  have field (d : Nat) (hd : d ≤ 56) (al : d % 8 = 0) :
      Borrowed q state query (state + BitVec.ofNat 64 d) 8 ∧
      (Span ⟨state,64⟩ (state + BitVec.ofNat 64 d) 8 ∨
        Span ⟨query,tableBytes⟩ (state + BitVec.ofNat 64 d) 8) :=
    ⟨.field d al (by omega),.inl (fieldSpan _ _ _ _ entry.stateExtent (by omega))⟩
  unfold publicTrace loopTrace at seen
  rcases List.mem_append.mp seen with pre|body
  · simp at pre
    rcases pre with rfl|rfl <;> simp [event] at data
  have fit : 0 + (slots q).length ≤ capacity := by simp [slots,entry.valid.2.2.2]
  rcases scan_mem body 0 (first _).symm fit with done|step|⟨row,inside,probe|hit⟩
  · simp at done
    rcases done with rfl|rfl|rfl <;> simp [event] at data
  · simp at step
    rcases step with rfl|rfl|rfl <;> simp [event] at data
  · simp at probe
    rcases probe with rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inl ⟨.row _ inside, .inr (by simpa using slot _ inside 0 (by decide))⟩
  · simp [foundTrace] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    all_goals obtain ⟨rfl,rfl⟩ := data
    · exact .inl (by simpa using field 0 (by decide) (by decide))
    · exact .inr ⟨rfl,(by simpa using slot _ inside 0 (by decide))⟩
    · exact .inl (field 8 (by decide) (by decide))
    · exact .inl (field 56 (by decide) (by decide))
    · exact .inr ⟨rfl,slot _ inside 8 (by decide)⟩
    · exact .inl (field 16 (by decide) (by decide))
    · exact .inr ⟨rfl,slot _ inside 16 (by decide)⟩
    · exact .inl (field 24 (by decide) (by decide))
    · exact .inr ⟨rfl,slot _ inside 24 (by decide)⟩
    · exact .inl (field 32 (by decide) (by decide))
    · exact .inr ⟨rfl,slot _ inside 32 (by decide)⟩
    · exact .inl (field 40 (by decide) (by decide))
    · exact .inr ⟨rfl,slot _ inside 40 (by decide)⟩
    · exact .inl (field 48 (by decide) (by decide))
    · exact .inr ⟨rfl,slot _ inside 48 (by decide)⟩

private theorem outsideMemory {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query stop q) (a : Address)
    (outside : ∀ x, Owned q query x → a ≠ p.physical x) :
    (expected p s query q).mem[a.toNat]? = s.mem[a.toNat]? := by
  have location (row : Address) (peers : List Word) (idx : Nat)
      (atRow : row = record query idx) (h : idx + peers.length ≤ capacity)
      (dest : Address) (sel : vacancy row peers = some dest) : InTable query dest := by
    induction peers generalizing idx row with
    | nil => simp [vacancy] at sel
    | cons peer tail ih =>
      rw [vacancy] at sel
      simp only [List.length_cons] at h
      split at sel
      · exact ⟨idx,by omega,(Option.some.inj sel).symm.trans atRow⟩
      · exact ih _ (idx+1) (by rw [atRow]; exact next _ _) (by omega) sel
  unfold expected reference
  cases sel : vacancy query q.peers with
  | none => rfl
  | some row =>
    have inside := location query q.peers 0 (first _).symm (by simp [entry.valid.2.2.2]) row sel
    have keep (m : Machine) (d : Nat) (al : d % 8 = 0) (fit : d ≤ 48) (v : Address) :
        (store p m (row + BitVec.ofNat 64 d) v).mem[a.toNat]? = m.mem[a.toNat]? := by
      apply patchWord_outside
      intro j hj
      rw [← entry.contiguous row inside d al fit j hj]
      exact outside _ (fits inside fit hj)
    have zero (m : Machine) (v : Address) :
        (store p m row v).mem[a.toNat]? = m.mem[a.toNat]? := by
      simpa using keep m 0 (by decide) (by decide) v
    unfold insert
    refine (keep _ 48 (by decide) (by decide) _).trans ?_
    refine (keep _ 40 (by decide) (by decide) _).trans ?_
    refine (keep _ 32 (by decide) (by decide) _).trans ?_
    refine (keep _ 24 (by decide) (by decide) _).trans ?_
    refine (keep _ 16 (by decide) (by decide) _).trans ?_
    refine (keep _ 8 (by decide) (by decide) _).trans ?_
    exact zero _ _

private theorem concurrency : ConcurrencyClaim := by
  intro p s base state query stop q entry slots size allowed
  obtain ⟨final, run, stable, code, memory⟩ := call entry
  have scheduled := run.schedule slots size allowed
  refine ⟨applyPeerWrites final slots.flatten, scheduled, by rw [applyPeerWrites_regs]; exact code, ?_⟩
  intro i bound
  have keep (t : Machine) (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe p base state query stop q w.1) :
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
  · intro p s base state query stop q entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, memory, entry.valid.2.2.2⟩
  · intro p s base state query stop q entry
    obtain ⟨final, run, stable, _, _⟩ := call entry
    exact ⟨final, run.serial, endsAt run.serial, stable.registers⟩
  · intro p s base state query stop q entry
    obtain ⟨final, run, _, _, memory⟩ := call entry
    exact ⟨final, run.serial, fun a outside => by rw [memory]; exact outsideMemory entry a outside,
      accesses entry⟩
  · intro p s base state query stop q entry
    obtain ⟨final, run, _, _, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _ entry.valid, fun _ _ repeated => deterministic run.serial repeated,
      retiresBefore run.serial⟩
  · exact concurrency
  · intro p s t base state query stop q r source target layout
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before.serial, after.serial, ?_⟩
    intro a b h k
    rw [(deterministic before.serial h).2, (deterministic after.serial k).2]
    unfold SameLayout at layout
    simp only [publicTrace,layout]
  · intro p s base state query stop q entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base state query stop q entry
    obtain ⟨final, run, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _ entry.valid⟩
  · intro p s base state query stop q entry
    obtain ⟨final, run, stable, _, memory⟩ := call entry
    exact ⟨final, run.serial, stable, memory⟩

end Libp2p.PromiseAdd.RISCV64
