import Proofs.OutDropARM64Serial

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span subspan)
open Copy.ARM64 (DataAccess)

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem actualPC {base : Addr} {s t : State} {event : Event}
    (one : Step base s t event) : event.1 = s.pc ∧
      (Span base 104 event.1 ∨ Span (callee base) 184 event.1) := by
  cases one with
  | wrapper i pc _ _ _ =>
    change s.pc = s.pc ∧ _
    exact ⟨rfl, .inl ⟨4*i.val, by have := i.isLt; omega, pc⟩⟩
  | copy actual =>
    rename_i i
    cases actual with
    | exec pc _ _ => exact ⟨rfl, .inr ⟨4*i.val, by have := i.isLt; omega, pc⟩⟩

private theorem eventPC {base : Addr} {s t : State} {events : List Event}
    (run : Retires base events s t) :
    ∀ event ∈ events, Span base 104 event.1 ∨ Span (callee base) 184 event.1 := by
  induction run with
  | done => simp
  | next one _ ih =>
    intro event member
    rcases List.mem_cons.mp member with rfl | later
    · exact (actualPC one).2
    · exact ih _ later

theorem oneDetermines {base : Addr} {s t u : State} {event other : Event}
    (e : ∀ a, Span base 104 a → ¬ Span (callee base) 184 a)
    (a : Step base s t event) (b : Step base s u other) : t = u := by
  have aPC := actualPC a
  have bPC := actualPC b
  cases a with
  | wrapper i pci live loaded permits =>
    cases b with
    | wrapper j pcj live' loaded' permits' =>
      have inst := Option.some.inj (loaded.symm.trans loaded')
      rw [inst]
    | copy nested =>
      rename_i j
      have atCopy : Span (callee base) 184 s.pc := by
        cases nested with
        | exec pc _ _ => exact ⟨4*j.val, by have := j.isLt; omega, pc⟩
      exact False.elim (e s.pc ⟨4*i.val, by have := i.isLt; omega, pci⟩ atCopy)
  | copy nested =>
    rename_i i
    cases b with
    | wrapper j pcj _ _ _ =>
      have atCopy : Span (callee base) 184 s.pc := by
        cases nested with
        | exec pc _ _ => exact ⟨4*i.val, by have := i.isLt; omega, pc⟩
      exact False.elim (e s.pc ⟨4*j.val, by have := j.isLt; omega, pcj⟩ atCopy)
    | copy nested' =>
      cases nested with
      | exec _ _ loaded =>
        cases nested' with
        | exec _ _ loaded' => rw [Option.some.inj (loaded.symm.trans loaded')]

theorem runDetermines {base : Addr} {s t u : State} {events : List Event}
    (e : ∀ a, Span base 104 a → ¬ Span (callee base) 184 a)
    (a : Retires base events s t) (b : Retires base events s u) : t = u := by
  induction a generalizing u with
  | done =>
    cases b
    rfl
  | next first _ ih =>
    cases b with
    | next second later =>
      exact ih ((oneDetermines e first second).symm ▸ later)

theorem terminationClaim : TerminationClaim := by
  intro base s e
  obtain ⟨t, run, abi, _, _, _, _⟩ := alwaysRetires e
  refine ⟨t, run, abi.1, ?_, fun other actual => runDetermines e.codeSeparate actual run⟩
  intro event member same
  rcases eventPC run event member with wrapper | copy
  · exact e.callerReturn.1 (same ▸ wrapper)
  · exact e.callerReturn.2 (same ▸ copy)

theorem timingClaim : TimingClaim := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro base s e
  obtain ⟨t, run, _, _, _, _, _⟩ := alwaysRetires e
  refine ⟨t, run, ?_⟩
  unfold trace
  split
  · simp <;> omega
  split
  · simp <;> omega
  rename_i notLarge notOver
  have valid : accepts (length s) (count s) := ⟨Nat.le_of_not_gt notOver, Nat.le_of_not_gt notLarge⟩
  have nested := Copy.ARM64.callLength (callee base) (calleeState base s)
  have result : (Copy.ARM64.readJob (calleeState base s)).count.toNat = length s - count s := by
    rw [descriptor]
    change (update s).toNat = _
    unfold update
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have := valid.2
    unfold capacity at this
    omega
  rw [result] at nested
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil]
  omega

theorem publicTraceClaim : PublicTraceClaim := by
  intro base s t se te inEq outEq stackEq lengthEq countEq
  obtain ⟨sf, sr, _, _, _, _, _⟩ := alwaysRetires se
  obtain ⟨tf, tr, _, _, _, _, _⟩ := alwaysRetires te
  have frameEq : frame s = frame t := congrArg (· - 96#64) stackEq
  have slotsEq (i : Nat) : slot s i = slot t i := congrArg (· + BitVec.ofNat 64 (8*i)) frameEq
  have viewEq : s.mem.read64 (input s) = t.mem.read64 (input t) := BitVec.eq_of_toNat_eq countEq
  have updateEq : update s = update t := by rw [update, update, lengthEq, countEq]
  have equals (i : Nat) : wrapperEvent base s i = wrapperEvent base t i := by
    unfold wrapperEvent
    repeat' split <;> simp_all
  have arg0 : (calleeState base s).readReg64 .x0 = (calleeState base t).readReg64 .x0 := slotsEq 2
  have arg1 : (calleeState base s).readReg64 .x1 = (calleeState base t).readReg64 .x1 := slotsEq 8
  have arg2 : (calleeState base s).readReg64 .x2 = (calleeState base t).readReg64 .x2 :=
    congrArg (· + 8#64) outEq
  have desc : Copy.ARM64.readJob (calleeState base s) = Copy.ARM64.readJob (calleeState base t) := by
    rw [descriptor, descriptor, viewEq, updateEq]
  have copy : Copy.ARM64.callTrace (callee base) (calleeState base s) =
      Copy.ARM64.callTrace (callee base) (calleeState base t) := by
    unfold Copy.ARM64.callTrace Copy.ARM64.callPlan
    rw [arg0, arg1, arg2, desc]
  refine ⟨sf, tf, sr, tr, ?_⟩
  unfold trace
  rw [lengthEq, countEq, copy, funext equals]

end Libp2p.OutDrop.ARM64
