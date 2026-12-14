import Requirements.MsProtoPutRISCV64Equal
import Proofs.MsProtoPutRISCV64Call

namespace Libp2p.MsProtoPut.RISCV64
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
    (publicTrace base state query out q).length ≤ 7 * q.count + 21 := by
  have len (p : Address) (i n : Nat) : (loopTrace base (source query q) p i n).length = 7*n+6 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [loopTrace, List.length_append, ih]
      change 7 + _ = _
      omega
  dsimp only [publicTrace, headerTrace]
  split <;> simp only [List.length_append, List.length_cons,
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
    (Borrowed q state query a n ∧ (Span ⟨state,16⟩ a n ∨ Span ⟨query,q.span⟩ a n)) ∨
      (((a = out ∧ n = 8) ∨ (OutByte out a ∧ n = 1)) ∧ Span ⟨out,144⟩ a n) := by
  have byte {a : Address} (target : OutByte out a) :
      (((a = out ∧ (1:Nat) = 8) ∨ (OutByte out a ∧ (1:Nat) = 1)) ∧ Span ⟨out,144⟩ a 1) := by
    refine ⟨.inr ⟨target,rfl⟩, ?_⟩
    obtain ⟨j,hj,rfl⟩ := target
    exact fieldSpan _ _ j _ entry.outExtent (by omega)
  dsimp only [publicTrace] at seen
  rcases List.mem_append.mp seen with head|tail
  · unfold headerTrace at head
    rcases List.mem_append.mp head with front|finish
    · rcases List.mem_append.mp front with first|extra
      · simp at first
        rcases first with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
        all_goals obtain ⟨rfl,rfl⟩ := data
        · exact .inl ⟨.count,.inl (fun j h => region_contains_offset _ entry.stateExtent _ (by change j < 16; omega))⟩
        · exact .inl ⟨.offset,.inl (fieldSpan _ _ 8 _ entry.stateExtent (by omega))⟩
        · exact .inr (byte ⟨8,by decide,rfl⟩)
      · split at extra
        · simp at extra
        · simp at extra
          rcases extra with rfl|rfl|rfl|rfl <;> simp [event] at data
          obtain ⟨rfl,rfl⟩ := data
          exact .inr (byte ⟨9,by decide,rfl⟩)
    · simp at finish
      rcases finish with rfl|rfl|rfl <;> simp [event] at data
      obtain ⟨rfl,rfl⟩ := data
      exact .inr ⟨.inl ⟨rfl,rfl⟩,fun j h => region_contains_offset _ entry.outExtent _ (by change j < 144; omega)⟩
  · have body (i k : Nat) (left : i + k = q.count)
        (member : o ∈ loopTrace base (source query q) (dest out q) i k) :
        (Borrowed q state query a n ∧ (Span ⟨state,16⟩ a n ∨ Span ⟨query,q.span⟩ a n)) ∨
      (((a = out ∧ n = 8) ∨ (OutByte out a ∧ n = 1)) ∧ Span ⟨out,144⟩ a n) := by
      induction k generalizing i with
      | zero =>
        simp [loopTrace] at member
        rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
        obtain ⟨rfl,rfl⟩ := data
        exact .inr (byte (newline_inside _ entry.valid (by omega)))
      | succ k ih =>
        rcases List.mem_append.mp member with now|later
        · simp at now
          rcases now with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [event] at data
          all_goals obtain ⟨rfl,rfl⟩ := data
          · refine .inl ⟨.body i (by omega),.inr ?_⟩
            rw [source, displacement, address_offset]
            exact fieldSpan _ _ (q.offset + i) _ entry.queryExtent (by unfold Request.span; omega)
          · exact .inr (byte (output_inside _ entry.valid (by omega)))
        · exact ih (i+1) (by omega) later
    exact body 0 _ (Nat.zero_add _) tail

private theorem outsideMemory {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (entry : Boundary p s base state query out stop q) (a : Address)
    (outside : ∀ i < 144, a ≠ p.physical (out + BitVec.ofNat 64 i)) :
    (expected p s out q).mem[a.toNat]? = s.mem[a.toNat]? := by
  have byte (m : Machine) (addr : Address) (v : BitVec 8) (field : OutByte out addr) :
      (writeByte p m addr v).mem[a.toNat]? = m.mem[a.toNat]? := by
    obtain ⟨i,hi,rfl⟩ := field
    have neq : (p.physical (out + BitVec.ofNat 64 i)).toNat ≠ a.toNat :=
      fun e => outside i hi (BitVec.eq_of_toNat_eq e.symm)
    simp only [writeByte,patchByte,Std.ExtHashMap.getElem?_insert,beq_iff_eq,neq,if_false]
  have body (m : Machine) (i n : Nat) (left : i + n = q.count) :
      (fill q (writeByte p) (dest out q) i m n).mem[a.toNat]? = m.mem[a.toNat]? := by
    induction n generalizing i m with
    | zero => exact byte _ _ _ (newline_inside _ entry.valid (by omega))
    | succ n ih =>
      rw [fill, ih _ (i+1) (by omega)]
      exact byte _ _ _ (output_inside _ entry.valid (by omega))
  rw [expected, ← layout_eq _ _ _ entry.valid, layout, body _ 0 _ (Nat.zero_add _)]
  have word (m : Machine) (v : Address) : (store p m out v).mem[a.toNat]? = m.mem[a.toNat]? := by
    apply patchWord_outside
    intro j bound
    rw [← entry.contiguous j bound]
    exact outside _ (by omega)
  rw [word]
  split
  · exact byte _ _ _ ⟨8,by decide,rfl⟩
  · exact (byte _ _ _ ⟨9,by decide,rfl⟩).trans (byte _ _ _ ⟨8,by decide,rfl⟩)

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
    obtain ⟨o,c⟩ := layout
    simp only [publicTrace,headerTrace,dest,Libp2p.MsProtoPut.source,Request.width,Request.short,Request.length,o,c]
    split <;> simp_all only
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

end Libp2p.MsProtoPut.RISCV64
