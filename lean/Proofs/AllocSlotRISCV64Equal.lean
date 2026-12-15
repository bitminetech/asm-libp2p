import Requirements.AllocSlotRISCV64Equal
import Proofs.AllocSlotRISCV64Call

namespace Libp2p.AllocSlot.RISCV64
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

private theorem eventBound (base state query out : Address) (q : Request) (v : Valid q) :
    (publicTrace base state query out q).length ≤ 11 * q.heads.length + 1270 := by
  have words (row : Address) (n : Nat) : (clearTrace base row out n).length = 5*n + 6 := by
    induction n generalizing row with
    | zero => rfl
    | succ n ih =>
      have h := ih (row+8)
      simp only [clearTrace,fill,List.length_append,List.length_cons,List.length_nil] at h ⊢
      omega
  have loop (row : Address) (flags : List Bool) :
      (loopTrace base row out q flags).length ≤ 11*flags.length+1267 := by
    induction flags generalizing row with
    | nil => simp [loopTrace,scan]
    | cons flag rest ih =>
      have limit := v.2.2.1
      have h := ih (row+BitVec.ofNat 64 (stride q))
      have h' := words row q.payload
      cases flag <;>
        simp only [loopTrace,scan,foundTrace,Bool.false_eq_true,↓reduceIte,List.length_append,
          List.length_cons,List.length_nil] at h ⊢ <;> omega
  have h := loop (query+BitVec.ofNat 64 q.offset) (slots q)
  have len : (slots q).length = q.heads.length := by simp [slots]
  rw [len] at h
  simp only [publicTrace, List.length_append, List.length_cons, List.length_nil]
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
    (Borrowed q state query a n ∧ (Span ⟨state,24⟩ a n ∨ Span ⟨query,q.offset + extent q⟩ a n)) ∨
    (n = 8 ∧ Writable q query out a ∧ (Span ⟨query,q.offset + extent q⟩ a n ∨ Span ⟨out,8⟩ a n)) := by
  have slot (off : Address) (inside : InTable q off) (k : Nat) (hk : k ≤ q.payload) :
      Span ⟨query,q.offset + extent q⟩ (query + off + bytes k) 8 := by
    intro j hj
    obtain ⟨idx,h,eq⟩ := fits inside query hk hj
    rw [eq,address_offset]
    exact region_contains_offset _ entry.queryExtent _ (show q.offset + idx < q.offset + extent q by omega)
  have result : Span ⟨out,8⟩ out 8 := by simpa using fieldSpan _ _ 0 8 entry.resultExtent (by decide)
  unfold publicTrace loopTrace at seen
  rcases List.mem_append.mp seen with pre|body
  · simp at pre
    rcases pre with rfl|rfl|rfl <;> simp [event] at data
    all_goals obtain ⟨rfl,rfl⟩ := data
    · have h : Borrowed q state query state 8 := by
        simpa using Borrowed.field (q := q) (state := state) (query := query) 0 rfl (by decide)
      exact .inl ⟨h,.inl (by simpa using fieldSpan _ _ 0 8 entry.stateExtent (by decide))⟩
    · exact .inl ⟨.field 8 rfl (by decide),.inl (fieldSpan _ _ 8 8 entry.stateExtent (by decide))⟩
    · exact .inl ⟨.field 16 rfl (by decide),.inl (fieldSpan _ _ 16 8 entry.stateExtent (by decide))⟩
  have fit : 0 + (slots q).length ≤ q.heads.length := by simp [slots]
  have addr : query+BitVec.ofNat 64 q.offset = query+atIndex q 0 := by rw [first]
  rcases scan_mem body 0 addr fit with done|advance|⟨off,inside,probe|found⟩
  · simp at done
    rcases done with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨rfl,.inl rfl,.inr result⟩
  · simp at advance
    rcases advance with rfl|rfl|rfl <;> simp [event] at data
  · simp at probe
    rcases probe with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inl ⟨.row _ inside,.inr (by simpa [bytes] using slot off inside 0 (Nat.zero_le _))⟩
  unfold foundTrace clearTrace at found
  rcases List.mem_append.mp found with header|payload
  · simp at header
    rcases header with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨rfl,start inside,.inl (by simpa [bytes] using slot off inside 0 (Nat.zero_le _))⟩
  have addr' : query+off = query+off+bytes 0 := by simp [bytes]
  rcases fill_mem payload 0 addr' with finish|⟨k,hk,part⟩
  · simp at finish
    rcases finish with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨rfl,.inl rfl,.inr result⟩
  · simp at part
    rcases part with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
    obtain ⟨rfl,rfl⟩ := data
    exact .inr ⟨rfl,.inr ⟨off,inside,k,by omega,rfl⟩,.inl (slot off inside k (by omega))⟩

private theorem outsideMemory {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (a : Address)
    (outside : ∀ x, Owned q query out x → a ≠ p.physical x) :
    (expected p s query out q).mem[a.toNat]? = s.mem[a.toNat]? := by
  have keep (m : Machine) (row value : Address) (w : Writable q query out row) :
      (store p m row value).mem[a.toNat]? = m.mem[a.toNat]? := by
    apply patchWord_outside
    intro j hj
    rw [← entry.contiguous row w j hj]
    exact outside _ (covers w hj)
  have clean (m : Machine) (row off : Address) (n idx : Nat) (inside : InTable q off)
      (atWord : row = query+off+bytes idx) (lim : idx+n = q.payload) :
      (clear (store p) row m n).mem[a.toNat]? = m.mem[a.toNat]? := by
    induction n generalizing row m idx with
    | zero => rfl
    | succ n ih =>
      have addr : row+8 = query+off+bytes (idx+1) := by rw [atWord,BitVec.add_assoc,← bytes_next];rfl
      rw [clear,ih _ _ (idx+1) addr (by omega)]
      exact keep _ _ _ (.inr ⟨off,inside,idx+1,by omega,addr⟩)
  have located (heads : List Word) (key off h : Address) (idx : Nat)
      (atRow : key = atIndex q idx) (lim : idx+heads.length = q.heads.length)
      (hit : vacancy q key heads = some (off,h)) : InTable q off := by
    induction heads generalizing key idx with
    | nil => simp [vacancy] at hit
    | cons x xs ih =>
      simp only [List.length_cons] at lim
      rw [vacancy] at hit
      split at hit
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        exact ⟨idx,by omega,atRow⟩
      · exact ih _ (idx+1) (by rw [atRow,next]) (by omega) hit
  unfold expected reference
  split
  · exact keep _ _ _ (.inl rfl)
  · rename_i off h hit
    have inside := located q.heads _ off h 0 (first _).symm (Nat.zero_add _) hit
    simp only [allocate]
    rw [keep _ _ _ (.inl rfl),clean _ _ _ _ 0 inside (by simp [bytes]) (Nat.zero_add _)]
    exact keep _ _ _ (start inside)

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
    exact ⟨final, run.serial, status, memory, entry.valid.2.2.2.1⟩
  · intro p s base state query out stop q entry
    obtain ⟨final, run, stable, _, _⟩ := call entry
    exact ⟨final, run.serial, endsAt run.serial, stable.registers⟩
  · intro p s base state query out stop q entry
    obtain ⟨final, run, _, _, memory⟩ := call entry
    exact ⟨final, run.serial, fun a outside => by rw [memory]; exact outsideMemory entry a outside,
      accesses entry⟩
  · intro p s base state query out stop q entry
    obtain ⟨final, run, _, _, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _ _ entry.valid, fun _ _ repeated => deterministic run.serial repeated,
      retiresBefore run.serial⟩
  · exact concurrency
  · intro p s t base state query out stop q r source target layout
    obtain ⟨left, before, _⟩ := call source
    obtain ⟨right, after, _⟩ := call target
    refine ⟨left, right, before.serial, after.serial, ?_⟩
    intro a b h k
    rw [(deterministic before.serial h).2, (deterministic after.serial k).2]
    unfold SameLayout at layout
    simp only [publicTrace,loopTrace,stride,layout.1,layout.2.1,layout.2.2]
  · intro p s base state query out stop q entry
    obtain ⟨final, run, _, status, memory⟩ := call entry
    exact ⟨final, run.serial, status, memory⟩
  · refine ⟨by decide +kernel, ?_⟩
    intro p s base state query out stop q entry
    obtain ⟨final, run, _⟩ := call entry
    exact ⟨final, run.serial, eventBound _ _ _ _ _ entry.valid⟩
  · intro p s base state query out stop q entry
    obtain ⟨final, run, stable, _, memory⟩ := call entry
    exact ⟨final, run.serial, stable, memory⟩

end Libp2p.AllocSlot.RISCV64
