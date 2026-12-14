import Proofs.GossipInReadyARM64Tail

namespace Libp2p.GossipInReady.ARM64

open Arm64
open VarintLength.ARM64 (ambient)

set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem execute {base : Addr} {s : State} (e : Entry base s) :
    ∃ t, Run base s t ∧ t.readReg64 .x0 = status ∧ t.mem = finalMemory s ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 2#5, 3#5, 9#5, 10#5] →
        t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ t.trace = s.trace ∧ ambient t = ambient s := by
  obtain ⟨f, fRun, fpc, fsp, fStatus, fMemory, fTrace, fAmbient, fRegs⟩ := returnsStream e
  let fr : StreamReturned base s f := ⟨fpc, fsp, fStatus, fMemory⟩
  obtain ⟨u, uRun, pc, sp, live, memory, trace, other, uRegs⟩ := returnsPeer e fr
  let returned : PeerReturned base s u := ⟨pc, sp, live, memory⟩
  let t := finished base s u
  have full : Run base s t :=
    ((((prefix_run e).append fRun).append (between_run e fr)).append uRun).append (tail_run e returned)
  have air : ambient t = (ambient u).writeReg64 .sp s.sp := rfl
  rw [other, fAmbient] at air
  refine ⟨t, full, rfl, rfl, rfl, rfl, live, rfl, rfl, ?_, trace.trans fTrace, air⟩
  intro i allowed
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at allowed
  obtain ⟨h0, h1, h2, h3, h9, h10⟩ := allowed
  have keepPeer := uRegs i (by simp [h0, h1, h3])
  have keepStream := fRegs i (by simp [h0, h1, h3])
  by_cases fp : i = 29#5
  · subst i
    rfl
  by_cases lr : i = 30#5
  · subst i
    rfl
  simp [t, finished, tailState, peerReady, between, streamReady, prefixState,
    State.setPC, State.setMem, State.writeReg64, State.readReg64,
    RegFile.read, RegFile.write, x1, x2, x9, x10, h0, h1, h2, h3, h9, h10, fp, lr] at *
  exact keepPeer.trans keepStream

end Libp2p.GossipInReady.ARM64
