import Proofs.QCloseX86_64Return
import Proofs.QCloseX86_64Schedule

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem serial {base : Val} {s : Cpu} {q : Input} (entry : Entry base s q) :
    ∃ final, Run base s q final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.regs.rax = status q ∧ final.mem = finalMemory base s q := by
  obtain ⟨setup, _⟩ := setup_effect entry
  obtain ⟨mid, nested, pc, live, sp, status, mem, _⟩ := leaf_run entry
  obtain ⟨final, returned, end₁, end₂, end₃, end₄, end₅⟩ := return_run entry pc live sp status mem
  exact ⟨final, append_trace (append_trace setup nested) returned, end₁, end₂, end₃, end₄, end₅⟩

theorem code_separate (base : Val) : Disjoint base image.length (callee base) QEvent.X86_64.image.length := by
  rintro a ⟨i, hi, here⟩ ⟨j, hj, there⟩
  have il : image.length = 77 := rfl
  have jl : QEvent.X86_64.image.length ≤ 80 := by decide +kernel
  have together := here.symm.trans there
  have addr : base = callee base + 80#64 := (BitVec.sub_add_cancel _ _).symm
  conv at together => lhs; arg 1; rw [addr]
  rw [BitVec.add_assoc] at together
  have offset := congrArg BitVec.toNat ((BitVec.add_right_inj (callee base)).mp together)
  have iFits : i < 2^64 := by omega
  have jFits : j < 2^64 := by omega
  have sumFits : 80 + i < 2^64 := by omega
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFits, Nat.mod_eq_of_lt jFits,
    show (80#64).toNat = 80 from rfl, Nat.mod_eq_of_lt sumFits] at offset
  omega

private theorem observation_pc (s : Cpu) (i : Instr) : (observation s i).1 = s.rip := by
  cases i with
  | mk op width =>
    cases op <;> try rfl
    rename_i target
    cases target <;> rfl

theorem step_in_code {base : Val} {s t : Cpu} {e : Event} (one : Step base s t e) :
    Span base image.length e.1 ∨ Span (callee base) QEvent.X86_64.image.length e.1 := by
  cases one with
  | caller i _ pc _ =>
    have fits : ∀ j : Fin 17, offsets[j.val]! < image.length := by decide +kernel
    exact .inl ⟨offsets[i.val]!, fits i, (observation_pc _ _).trans pc⟩
  | callee isLeaf _ => exact .inr isLeaf

theorem trace_in_code {base : Val} {s t : Cpu} {es : List Event} (run : Retires base es s t) :
    ∀ e ∈ es, Span base image.length e.1 ∨ Span (callee base) QEvent.X86_64.image.length e.1 := by
  induction run with
  | done => simp
  | next one _ ih =>
    intro e found
    rcases List.mem_cons.mp found with rfl | later
    · exact step_in_code one
    · exact ih e later

private theorem step_unique {base : Val} {s t u : Cpu} {e f : Event}
    (l : Step base s t e) (r : Step base s u f) (same : e.1 = f.1) : t = u := by
  cases l with
  | caller i _ pc decoded =>
    cases r with
    | caller j _ _ other =>
      rw [decoded] at other
      rw [Option.some.inj other]
    | callee inside ran =>
      have fits : ∀ j : Fin 17, offsets[j.val]! < image.length := by decide +kernel
      rw [observation_pc] at same
      exact (code_separate base _ ⟨offsets[i.val]!, fits i, pc⟩ (same.symm ▸ inside)).elim
  | callee inside ran =>
    cases r with
    | caller i _ pc _ =>
      have fits : ∀ j : Fin 17, offsets[j.val]! < image.length := by decide +kernel
      rw [observation_pc] at same
      exact (code_separate base _ ⟨offsets[i.val]!, fits i, pc⟩ (same ▸ inside)).elim
    | callee _ other =>
      cases ran with
      | exec _ _ decoded =>
        cases other with
        | exec _ _ loaded =>
          rw [decoded] at loaded
          rw [Option.some.inj loaded]

theorem serial_unique {base : Val} {s t u : Cpu} {es : List Event}
    (l : Retires base es s t) (r : Retires base es s u) : t = u := by
  induction l generalizing u with
  | done => cases r; rfl
  | next one _ ih =>
    cases r with
    | next other tail =>
      cases step_unique one other rfl
      exact ih tail

theorem full_length {base : Addr} {s : Cpu} {q : Input} (e : Entry base s q) :
    (fullTrace base s q).length = (if q.fits then 35 else 23) := by
  unfold fullTrace setupTrace leafTrace returnTrace QEvent.X86_64.path
  simp only [List.length_append, List.length_map, List.length_range,
    reservation_fits q e.queueLayout]
  by_cases h : q.fits <;> simp [h]

theorem public_trace {base : Addr} {s t : Cpu} {q c : Input}
    (state : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi)
    (stack : s.regs.rsp = t.regs.rsp) (header : q.header = c.header) :
    fullTrace base s q = fullTrace base t c := by
  have offer : reservation q = reservation c := by simp [reservation, header]
  have enough : q.fits = c.fits := by simp [Input.fits, header]
  simp [fullTrace, setupTrace, leafTrace, returnTrace, queueWord, slot, privateStack,
    state, input, stack, offer, enough]

end Libp2p.QClose.X86_64
