import Requirements.BehaviourPenaltyRISCV64Equal
import Proofs.BehaviourPenaltyRISCV64Call
import Proofs.BehaviourPenaltyRISCV64Numeric
import Proofs.BehaviourPenaltyRISCV64PublicTrace
import Proofs.VarintLengthRISCV64Output

namespace Libp2p.BehaviourPenalty.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchByte patchWord_mem_congr patchWord_byte
  applyPeerWrites mappedBytes_peers view_patch_peer)

private def scalarEntry (p : Placement) (s : Machine) : ScalarState :=
  { regs := fun r => (projectReg s r).getD 0, readWord := fun a => mappedBytes (p.view s) a 8 }

private theorem entryView {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    RegisterView s (scalarEntry p s) := by
  intro r
  by_cases zero : (r == zreg) = true
  · cases r with
    | Regidx i =>
      change (i == 0#5) = true at zero
      have h := beq_iff_eq.mp zero
      subst i
      rfl
  · obtain ⟨w,h⟩ := entry.gprs r
    have view : (scalarEntry p s).read r = w := by
      unfold ScalarState.read scalarEntry
      rw [if_neg zero]
      change (projectReg s r).getD 0 = w
      rw [h]
      rfl
    exact h.trans (congrArg some view.symm)

private def loaded (c : Call) (p : Placement) (s : Machine) : ScalarState :=
  let base := scalarEntry p s
  (base.write (.Regidx 11) (base.readWord c.count)).write (.Regidx 13) (base.readWord c.counter)

private theorem word_to_flags (invalid inexact : Bool) :
    (invalidWord invalid ||| inexactWord inexact).setWidth 5 =
      ((if invalid then 16#5 else 0) ||| (if inexact then 1#5 else 0)) := by
  cases invalid <;> cases inexact <;> decide +kernel

private theorem storedBytes {c : Call} {p : Placement} {s t : Machine} (entry : Entry c p s)
    {value : Word} (mem : t.mem = (patchWord s (p.physical c.counter) value).mem) : counterBytes c p t value := by
  intro i hi
  have k := patchWord_byte s (p.physical c.counter) value i hi
  change (patchWord s (p.physical c.counter) value).mem[(addressAt (p.physical c.counter) i).toNat]? = _ at k
  rw [← entry.writableContiguous i hi, ← mem] at k
  change (t.mem[(p.physical (addressAt c.counter i)).toNat]?).getD 0 = _
  rw [k]
  rfl

private theorem patchOutside {s : Machine} (physical value addr : Address)
    (h : ∀ i < 8, addr ≠ addressAt physical i) :
    (patchWord s physical value).mem[addr.toNat]? = s.mem[addr.toNat]? := by
  unfold patchWord
  have all : ∀ i ∈ List.range 8, addr ≠ addressAt physical i := by
    intro i hi
    exact h i (List.mem_range.mp hi)
  generalize List.range 8 = is at all ⊢
  induction is generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih (fun j hj => all j (List.mem_cons_of_mem _ hj))]
    have neq : (addressAt physical i).toNat ≠ addr.toNat := by
      intro eq
      exact all i (by simp) (BitVec.eq_of_toNat_eq eq.symm)
    change (s.mem.insert (addressAt physical i).toNat ((value >>> (8 * i)).setWidth 8))[addr.toNat]? = _
    rw [Std.ExtHashMap.getElem?_insert]
    rw [if_neg (fun eq => neq (beq_iff_eq.mp eq))]

private theorem scheduleBytes {c : Call} {p : Placement} {s : Machine} {value : Word}
    (exactBytes : counterBytes c p s value) (writes : List (Address × BitVec 8))
    (safe : ∀ w ∈ writes, PeerSafe c p w.1) : counterBytes c p (applyPeerWrites s writes) value := by
  induction writes generalizing s with
  | nil => exact exactBytes
  | cons w rest ih =>
    apply ih ?_ (fun x hx => safe x (List.mem_cons_of_mem _ hx))
    intro i hi
    rw [view_patch_peer p s w.1 (addressAt c.counter i) w.2 ((safe w (by simp)).buffers _ (by simp [Call.buffers]) i hi)]
    exact exactBytes i hi

private theorem events_before_return {c : Call} {p : Placement} {s t : Machine} {events : List TraceEvent}
    (run : Closed c p s events t) :
    ∀ e ∈ events, e.pc ≠ c.back := by
  induction run with
  | done => simp
  | next edge _ ih =>
    intro e h he
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨site, _, step, eq⟩ := (edge [] (by simp)).linked
      have equal : (observed c site _).pc = c.back := congrArg TraceEvent.pc eq ▸ he
      exact step.inside (step.pc.trans (congrArg some equal))
    · exact ih e h he

private structure Evidence (c : Call) (p : Placement) (s : Machine) (events : List TraceEvent)
    (t : Machine) (path : List Nat) : Prop where
  run : Run c p s events t
  result : TailResult c p s t (reference c p s).1 (raisedFlags (reference c p s).2)
  kept : Kept s t
  outside : memoryFootprint c p s t
  bytes : counterBytes c p t (reference c p s).1
  length : events.length ≤ 617
  trace : events = expectedTrace c ([0,2] ++ path ++ [332,336,338,340])
  overflow : (reference c p s).2.overflow = false
  underflow : (reference c p s).2.underflow = false
  denormal : (reference c p s).2.denormalOperand = false

private theorem evaluate {c : Call} {p : Placement} {s : Machine} (entry : Entry c p s) :
    ∃ fuel out path events t, runUntil 332 fuel 4 (loaded c p s) = some (path,out) ∧
      Evidence c p s events t path := by
  obtain ⟨fuel, out, path, count, exec, ref⟩ := numeric_path (loaded c p s)
  obtain ⟨events, before, final, closed, pcs, unchanged, control, tail, stable, access, trace⟩ :=
    scalarCall_refines entry (entryView entry) (fun _ => rfl) exec
  have old : (loaded c p s).read (.Regidx 13) = mappedBytes (p.view s) c.counter 8 := rfl
  have countWord : (loaded c p s).read (.Regidx 11) = mappedBytes (p.view s) c.count 8 := rfl
  unfold outcome at ref
  rw [old, countWord] at ref
  change out.read (.Regidx 13) = (reference c p s).1 ∧
    out.read (.Regidx 12) = invalidWord (reference c p s).2.invalid ||| inexactWord (reference c p s).2.inexact ∧
    (reference c p s).2.overflow = false ∧ (reference c p s).2.underflow = false ∧
    (reference c p s).2.denormalOperand = false at ref
  obtain ⟨word, flags, ov, uf, denorm⟩ := ref
  have rf : (out.read (.Regidx 12)).setWidth 5 = raisedFlags (reference c p s).2 :=
    (congrArg (BitVec.setWidth 5) flags).trans (word_to_flags _ _)
  rw [word,rf] at tail
  have mem := tail.memory.trans (patchWord_mem_congr before s _ _ unchanged)
  have tailInitial : TailResult c p s final (reference c p s).1 (raisedFlags (reference c p s).2) := by
    obtain ⟨ctl, status, fcsr, mstatus, afterCtl, afterStatus⟩ := tail.floating
    exact ⟨mem, tail.returned, tail.status, ctl,status, control.1.symm.trans fcsr,
      control.2.symm.trans mstatus, afterCtl,afterStatus⟩
  have length := congrArg List.length pcs
  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at length
  have bound := runUntil_length exec
  refine ⟨fuel,out,path,events,final,exec,⟨⟨closed,access⟩,tailInitial,stable.1,?_,
    storedBytes entry mem,by omega,trace,ov,uf,denorm⟩⟩
  intro a notWritten
  rw [mem]
  exact patchOutside _ _ a notWritten

private theorem reference_claim : ReferenceClaim := by
  intro c p s entry
  obtain ⟨_,_,_,events,t,_,e⟩ := evaluate entry
  exact ⟨events,t,e.run,e.result,e.bytes⟩

private theorem abi_claim : ABIClaim := by
  intro c p s entry
  obtain ⟨_,_,_,events,t,_,e⟩ := evaluate entry
  exact ⟨events,t,e.run,e.result.returned,e.result.status,e.kept.registers⟩

private theorem memory_claim : MemoryClaim := by
  intro c p s entry
  obtain ⟨_,_,_,events,t,_,e⟩ := evaluate entry
  exact ⟨events,t,e.run,e.outside,e.bytes⟩

private theorem termination_claim : TerminationClaim := by
  intro c p s entry
  obtain ⟨_,_,_,events,t,_,e⟩ := evaluate entry
  exact ⟨events,t,e.run,e.length,e.result.returned,events_before_return e.run.retires⟩

private theorem concurrency_claim : ConcurrencyClaim := by
  intro c p s entry
  obtain ⟨_,_,_,events,t,_,e⟩ := evaluate entry
  exact ⟨events,t,e.run,fun slots len safe => ⟨e.run.retires.schedule slots len safe,
    scheduleBytes e.bytes slots.flatten safe⟩⟩

private theorem public_trace_claim : PublicTraceClaim := by
  intro c p q s t es et counter count
  obtain ⟨fuel,_,path,events,u,run,e⟩ := evaluate es
  obtain ⟨_,_,other,events',v,run',e'⟩ := evaluate et
  have eq := input_agree (loaded c p s) (loaded c q t) count counter
  obtain ⟨_, same⟩ := same_middle_path (by decide) eq run
  have h : path = other := runUntil_unique same run'
  have both := e.trace.trans ((congrArg (fun pth => expectedTrace c ([0,2] ++ pth ++ [332,336,338,340])) h).trans e'.trace.symm)
  exact ⟨events,u,v,e.run,both.symm ▸ e'.run⟩

private theorem disclosure_claim : DisclosureClaim := by
  intro c p s entry
  obtain ⟨_,_,_,events,t,_,e⟩ := evaluate entry
  exact ⟨events,t,e.run,e.outside,e.result,e.overflow,e.underflow,e.denormal⟩

private theorem timing_claim : TimingClaim :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, termination_claim, public_trace_claim⟩

private theorem effects_claim : EffectsClaim := by
  intro c p s entry
  obtain ⟨_,_,_,events,t,_,e⟩ := evaluate entry
  exact ⟨events,t,e.run,e.kept.tags,e.kept.effects,e.kept.cycles,e.kept.choices⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨reference_claim,abi_claim,memory_claim,termination_claim,concurrency_claim,
    public_trace_claim,disclosure_claim,timing_claim,effects_claim⟩

end Libp2p.BehaviourPenalty.RISCV64

#print axioms Libp2p.BehaviourPenalty.RISCV64.equal
