import Proofs.MplexEmitARM64Invoke
import Proofs.PeerEvictARM64Memory

namespace Libp2p.MplexEmit.ARM64

open Arm64
open PeerEvict.ARM64 (Stable)

attribute [local instance] placement
set_option maxRecDepth 28000
set_option maxHeartbeats 4000000

open Libp2p.VarintPut.ARM64 in
private theorem writerStable (base : Word) (s : State) (inst : Instr)
    (leaf : inst ∈ VarintPut.ARM64.instructions) (grant : accessGranted s inst) :
    Stable (fun _ => True) s.mem ((VarintPut.ARM64.program base).evalInst inst s).mem := by
  have prev := Stable.refl (fun _ => True) s.mem
  simp only [VarintPut.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have readable : s.mem.canRead (s.readReg64 .x0) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_load_input _ _ readable]
    exact prev
  · have grants : s.mem.canWrite (s.readReg64 .x1 + 8) 8 = true ∧ s.mem.canWrite (s.readReg64 .x1 + 8 + 8#64) 8 = true := by
      simpa [accessGranted, evalAddrMode] using grant
    rw [eval_zero_output _ _ grants.1 grants.2]
    exact ((prev.word (p:=s.readReg64 .x1 + 8) (v:=0) (fun _ _ => trivial)).word
      (p:=s.readReg64 .x1 + 8 + 8) (v:=0) (fun _ _ => trivial))
  · exact prev
  · exact prev
  · change Stable _ _ (if !s.pstate.c then s.setPC (s.pc + 20) else s.advancePC).mem
    split <;> exact prev
  · exact prev
  · have writable : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_byte _ _ _ writable]
    exact ChunkTake.ARM64.byteStable prev (a:=s.readReg64 .x3) trivial ((s.readReg64 .x0).truncate 8)
  · exact prev
  · have jump : (VarintPut.ARM64.program base).evalInst (.b (-20)) s = s.setPC (s.pc + 0xffffffffffffffec#64) := rfl
    have project (pc : Word) : (s.setPC pc).mem = s.mem := rfl
    rw [jump,project]
    exact prev
  · have writable : s.mem.canWrite (s.readReg64 .x3) 1 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_byte _ _ _ writable]
    exact ChunkTake.ARM64.byteStable prev (a:=s.readReg64 .x3) trivial ((s.readReg64 .x2).truncate 8)
  · exact prev
  · exact prev
  · have writable : s.mem.canWrite (s.readReg64 .x1 + 0#64) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    rw [eval_store_length _ _ writable]
    exact prev.word (p:=s.readReg64 .x1 + 0#64) (v:=s.readReg64 .x3) (fun _ _ => trivial)
  · exact prev
  · exact prev

private theorem wrapperStable (base : Word) (s : State) (i : Fin 10)
    (ok : MplexHeader.ARM64.allowed s MplexHeader.ARM64.instructions[i.val]!) :
    Stable (fun _ => True) s.mem
      ((MplexHeader.ARM64.program base).evalInst MplexHeader.ARM64.instructions[i.val]! s).mem := by
  have prev := Stable.refl (fun _ => True) s.mem
  have two (a x y : Word) : Stable (fun _ => True) s.mem
      ((s.mem.write64 a x).write64 (a+8) y) :=
    (prev.word (fun _ _ => trivial)).word (fun _ _ => trivial)
  have choices : ∀ j : Fin 10, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
      j = 7 ∨ j = 8 ∨ j = 9 := by decide +kernel
  rcases choices i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Stable _ _ ((MplexHeader.ARM64.program base).evalInst MplexHeader.ARM64.instructions[0]! s).mem
    rw [MplexHeader.ARM64.spill_return _ _ ok.1 ok.2.1 ok.2.2]
    have project (m : Memory) (a : Word) : ((s.setMem m).writeReg64 .sp a).advancePC.mem = m := rfl
    rw [project]
    exact two (s.sp + (-32)) (s.readReg64 .x29) (s.readReg64 .lr)
  · exact prev
  · change Stable _ _ ((MplexHeader.ARM64.program base).evalInst MplexHeader.ARM64.instructions[2]! s).mem
    rw [MplexHeader.ARM64.spill_arguments _ _ ok.1 ok.2.1 ok.2.2]
    exact two (s.sp+16) (s.readReg64 .x0) (s.readReg64 .x1)
  · exact prev
  · change Stable _ _ ((MplexHeader.ARM64.program base).evalInst MplexHeader.ARM64.instructions[4]! s).mem
    rw [MplexHeader.ARM64.restore_arguments _ _ ok.1 ok.2.1 ok.2.2]
    exact prev
  · exact prev
  · exact prev
  · exact prev
  · change Stable _ _ ((MplexHeader.ARM64.program base).evalInst MplexHeader.ARM64.instructions[8]! s).mem
    rw [MplexHeader.ARM64.restore_return _ _ ok.1 ok.2.1 ok.2.2]
    exact prev
  · exact prev

theorem headerStable {b : Word} {s t : State} {es : List VarintPut.ARM64.Access}
    (run : MplexHeader.ARM64.Retires b s es t) :
    Stable (fun _ => True) s.mem t.mem := by
  induction run with
  | done => exact Stable.refl _ _
  | cpu step _ ih =>
    refine ChunkTake.ARM64.thenWrite ?_ ih
    cases step with
    | wrapper w =>
      rw [w.1.2.2.2]
      exact wrapperStable _ _ _ w.2
    | writer e =>
      cases e with
      | exec _ _ listed allowed => exact writerStable _ _ _ listed allowed

end Libp2p.MplexEmit.ARM64
