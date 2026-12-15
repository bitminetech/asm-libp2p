import Requirements.PromiseKeepRISCV64Equal
import Proofs.PromiseKeepRISCV64Call

namespace Libp2p.PromiseKeep.RISCV64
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
    (publicTrace base state query q).length ≤ 342 * capacity + 7 := by
  have bytes (row : Word) (i left : Nat) :
      (byteTrace base state row i left).length ≤ 10 * left + 2 := by
    induction left generalizing i with
    | zero => simp [byteTrace,compareBytes]
    | succ n ih =>
      have h := ih (i+1)
      simp only [byteTrace, compareBytes, List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega
  have bound (row : Word) (tag : Tag) : (visitTrace base state row q.count tag).length ≤ 342 := by
    have h := bytes row 0 q.count
    have lim := v.2.1
    cases tag with
    | vacant | other => simp [visitTrace]
    | checked bit => cases bit <;> simp [visitTrace,finishTrace] <;> omega
  have loop (row : Word) (tags : List Tag) :
      (loopTrace base state row q.count tags).length ≤ 342*tags.length+4 := by
    induction tags generalizing row with
    | nil => simp [loopTrace,scan]
    | cons tag rest ih =>
      have h := ih (row+56)
      have size := bound row tag
      simp only [loopTrace, scan, List.length_append, List.length_cons] at h ⊢
      omega
  have h := loop query (slots q)
  have len : (slots q).length = capacity := by simp [slots,v.2.2]
  rw [len] at h
  simp only [publicTrace, List.length_append, List.length_cons, List.length_nil]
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
    (Borrowed q state query a n ∧ (Span ⟨state,40⟩ a n ∨ Span ⟨query,tableBytes⟩ a n)) ∨
    (n = 8 ∧ Span ⟨query,tableBytes⟩ a n) := by
  have slot (row : Address) (inside : InTable query row) (d : Nat) (hd : d ≤ 48) :
      Span ⟨query,tableBytes⟩ (row + BitVec.ofNat 64 d) 8 := by
    intro j hj
    obtain ⟨idx,h,eq⟩ := fits inside hd hj
    rw [eq]
    exact region_contains_offset _ entry.queryExtent idx h
  unfold publicTrace loopTrace at seen
  rcases List.mem_append.mp seen with pre|body
  · simp at pre
    rcases pre with rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inl ⟨.field,.inl (by simpa using fieldSpan _ _ 0 8 entry.stateExtent (by decide))⟩
  have fit : 0 + (slots q).length ≤ capacity := by simp [slots,entry.valid.2.2]
  rcases scan_mem body 0 (first _).symm fit with done|⟨row,tag,inside,hit⟩
  · simp at done
    rcases done with rfl|rfl|rfl <;> simp [event] at data
  have lo := slot row inside 0 (by decide)
  have hi := slot row inside 16 (by decide)
  cases tag with
  | vacant =>
    simp [visitTrace] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inl ⟨.row _ inside,.inr (by simpa using lo)⟩
  | other =>
    simp [visitTrace] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    all_goals obtain ⟨rfl,rfl⟩ := data
    · exact .inl ⟨.row _ inside,.inr (by simpa using lo)⟩
    · exact .inl ⟨.length _ inside,.inr hi⟩
  | checked bit =>
    simp only [visitTrace,List.mem_append] at hit
    rcases hit with (((probe|length)|init)|bytes)|last
    · simp at probe
      rcases probe with rfl|rfl|rfl <;> simp [event] at data
      obtain ⟨rfl,rfl⟩ := data
      exact .inl ⟨.row _ inside,.inr (by simpa using lo)⟩
    · simp at length
      rcases length with rfl|rfl <;> simp [event] at data
      obtain ⟨rfl,rfl⟩ := data
      exact .inl ⟨.length _ inside,.inr hi⟩
    · simp at init
      rcases init with rfl|rfl <;> simp [event] at data
    · unfold byteTrace at bytes
      rcases byte_mem bytes with stop|⟨i,lt,part⟩
      · simp at stop
        subst o
        simp [event] at data
      simp only [Nat.zero_add] at lt
      have upper := entry.valid.2.1
      simp at part
      rcases part with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
      all_goals obtain ⟨rfl,rfl⟩ := data
      · exact .inl ⟨.input _ lt,.inl (by simpa [BitVec.ofNat_add,BitVec.add_assoc] using fieldSpan _ _ (i+8) 1 entry.stateExtent (by omega))⟩
      · refine .inl ⟨.id _ inside _ lt,.inr ?_⟩
        intro j hj
        obtain ⟨idx,h,eq⟩ := room inside (by omega : i+24+j < 56)
        have address : row + BitVec.ofNat 64 i + 24#64 + BitVec.ofNat 64 j = query + BitVec.ofNat 64 idx :=
          by simpa [BitVec.ofNat_add,BitVec.add_assoc] using eq
        rw [address]
        exact region_contains_offset _ entry.queryExtent idx h
    · cases bit
      · simp [finishTrace] at last
        rcases last with rfl|rfl|rfl|rfl <;> simp [event] at data
      · simp [finishTrace] at last
        rcases last with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
        obtain ⟨rfl,rfl⟩ := data
        exact .inr ⟨rfl,by simpa using lo⟩

private theorem outsideMemory {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (entry : Boundary p s base state query stop q) (a : Address)
    (outside : ∀ x, Owned q query x → a ≠ p.physical x) :
    (expected p s query q).mem[a.toNat]? = s.mem[a.toNat]? := by
  have keep (m : Machine) (row : Address) (inside : InTable query row) :
      (store p m row free).mem[a.toNat]? = m.mem[a.toNat]? := by
    apply patchWord_outside
    intro j hj
    have cont : p.physical (row + BitVec.ofNat 64 j) = p.physical row + BitVec.ofNat 64 j := by
      simpa using entry.contiguous row inside 0 (by decide) (by decide) j hj
    rw [← cont]
    exact outside _ (room inside (by omega))
  have invariant (m : Machine) (row : Address) (rows : List Entry) (idx : Nat)
      (atRow : row = record query idx) (h : idx + rows.length ≤ capacity) :
      (sweep (store p) q row m rows).mem[a.toNat]? = m.mem[a.toNat]? := by
    induction rows generalizing m idx row with
    | nil => rfl
    | cons e tail ih =>
      simp only [List.length_cons] at h
      rw [sweep,ih _ _ (idx+1) (by rw [atRow]; exact next _ _) (by omega)]
      split
      · exact keep _ _ ⟨idx,by omega,atRow⟩
      · rfl
  exact invariant s query q.entries 0 (first _).symm (by simp [entry.valid.2.2])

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
    exact ⟨final, run.serial, status, memory, entry.valid.2.2⟩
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
    simp only [publicTrace,layout.1,layout.2]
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

end Libp2p.PromiseKeep.RISCV64
