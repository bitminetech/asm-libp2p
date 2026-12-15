import Proofs.IdxFindLayout
import Proofs.IdxFindAccess
import Requirements.IdxFindRISCV64Equal
import Proofs.IdxFindRISCV64Call

namespace Libp2p.IdxFind.RISCV64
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
    (publicTrace base state query out q).length ≤ (10 * q.count + 22) * q.entries.length + 20 := by
  have len := scan_bound (name q) (proposal query q) [event base 9,event base 10,event base 11 (some (cell state q q.entries.length,4)),event base 12,event base 31]
    (fun i => [event base 9,event base 10,event base 11 (some (cell state q i,4)),event base 12,event base 13,event base 14,event base 15,event base 16 (some (record state q i,8)),event base 17])
    [event base 18] [event base 19]
    (fun l r => [event base 20,event base 21,event base 22 (some (l,1)),event base 23 (some (r,1)),event base 24])
    [event base 25,event base 26] [event base 27,event base 28,event base 29,event base 30]
    10 22 (fun _ _ => by simp) (fun _ => by simp) (record state q) 0 (q.entries.map Entry.name)
  rw [name_length,List.length_map] at len
  change (loopTrace base state query q 0 q.entries).length ≤
    (10 * q.count + 22) * q.entries.length + 5 at len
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
    (Borrowed q state query a n ∧ (Span ⟨state,q.extent⟩ a n ∨ Span ⟨query,80⟩ a n)) ∨
      ((a = out ∧ n = 8) ∧ Span ⟨out,8⟩ a n) := by
  rcases List.mem_append.mp seen with first|last
  · rcases List.mem_append.mp first with pre|loop
    · simp [headerTrace] at pre
      rcases pre with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
      all_goals obtain ⟨rfl,rfl⟩ := data
      · exact .inl ⟨by simpa using (Borrowed.header (q := q) (state := state) (query := query) 0 (by decide)),
          .inr (by simpa using fieldSpan query _ 0 8 entry.queryExtent (by decide))⟩
      · exact .inl ⟨.header 1 (by decide),.inr (fieldSpan query _ 8 8 entry.queryExtent (by decide))⟩
      · exact .inl ⟨.header 2 (by decide),.inr (fieldSpan query _ 16 8 entry.queryExtent (by decide))⟩
      · exact .inl ⟨.header 3 (by decide),.inr (fieldSpan query _ 24 8 entry.queryExtent (by decide))⟩
      · exact .inl ⟨.header 4 (by decide),.inr (fieldSpan query _ 32 8 entry.queryExtent (by decide))⟩
      · exact .inl ⟨.header 5 (by decide),.inr (fieldSpan query _ 40 8 entry.queryExtent (by decide))⟩
    · unfold loopTrace at loop
      rcases scan_mem entry.valid loop with quiet|⟨i,inside,row⟩|⟨i,inside,k,lim,cap,bytes⟩
      · simp at quiet
        rcases quiet with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
        obtain ⟨rfl,rfl⟩ := data
        exact .inl ⟨.slot q.entries.length,.inl (fieldSpan state _ (q.index + pos q q.entries.length * 4)
          4 entry.stateExtent (cell_bound entry.valid _))⟩
      · have bound := record_bound entry.valid inside
        simp at row
        rcases row with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
        all_goals obtain ⟨rfl,rfl⟩ := data
        · exact .inl ⟨.slot i,.inl (fieldSpan state _ (q.index + pos q i * 4)
            4 entry.stateExtent (cell_bound entry.valid _))⟩
        exact .inl ⟨.row i inside,.inl (fieldSpan state _ (q.table + row q i * q.stride)
          8 entry.stateExtent (by omega))⟩
      · have bound := record_bound entry.valid inside
        have size := count_bound entry.valid
        simp at bytes
        rcases bytes with rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
        all_goals obtain ⟨rfl,rfl⟩ := data
        · refine .inl ⟨.input k lim,.inr ?_⟩
          simpa [proposal,BitVec.ofNat_add,BitVec.add_assoc] using
            fieldSpan query _ (48 + k) 1 entry.queryExtent (by omega)
        · refine .inl ⟨.byte i k inside cap,.inl ?_⟩
          simpa [record,BitVec.ofNat_add,BitVec.add_assoc] using
            fieldSpan state _ (q.table + row q i * q.stride + 8 + k) 1 entry.stateExtent (by omega)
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
    exact ⟨final, run.serial, status, memory, outcome q⟩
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
    obtain ⟨cells,records,len,needle,names⟩ := same_addresses layout state
    simp only [publicTrace,loopTrace,proposal,cells,records,len,needle,names]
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

end Libp2p.IdxFind.RISCV64
