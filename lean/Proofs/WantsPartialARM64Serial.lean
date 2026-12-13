import Proofs.WantsPartialARM64Return

namespace Libp2p.WantsPartial.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

theorem execute {base : Addr} {s : State} (e : Entry base s) :
    ∃ t, Run base s t ∧ t.readReg64 .x0 = status ∧ t.mem = finalMemory s ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] →
        t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ t.trace = s.trace ∧ ambient t = ambient s := by
  obtain ⟨f, fRun, fpc, fsp, fStatus, fMemory, fTrace, fAmbient, fReg⟩ := returnsFlags e
  let fr : FlagsReturned base s f := ⟨fpc, fsp, fStatus, fMemory⟩
  obtain ⟨u, tRun, returned, tReg⟩ := returnsTopic e fr fTrace fAmbient
  let t := finished base s u
  have full : Run base s t :=
    ((((prefix_run e).append fRun).append (between_retire e fr)).append tRun).append (suffix_retire e returned)
  obtain ⟨_, _, live, _, trace, other⟩ := returned
  have air : ambient t = (ambient u).writeReg64 .sp s.sp := rfl
  rw [other] at air
  refine ⟨t, full, rfl, rfl, rfl, rfl, live, rfl, rfl, ?_, trace, air⟩
  intro i allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at allowed
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := allowed
  have keepTopic := tReg i (by simp [h0, h1, h3])
  have keepFlags := fReg i (by simp [h0, h3, h4, h5])
  by_cases fp : i = 29#5
  · subst i
    rfl
  by_cases lr : i = 30#5
  · subst i
    rfl
  simp [t, finished, restored, zeroed, stored, outputReady, combined, extracted,
    loadedWord, recordReady, loadedArgs, loadedState, topicReady, between, flagsReady,
    prefixState, State.setPC, State.setMem, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, x1, x2, x3, x4, x5, h0, h1, h2, h3, h4, h5, fp, lr] at *
  exact keepTopic.trans keepFlags

end Libp2p.WantsPartial.ARM64
