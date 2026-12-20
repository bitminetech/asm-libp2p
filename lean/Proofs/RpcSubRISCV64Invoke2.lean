import Proofs.RpcSubRISCV64Shield
import Models.RpcSubRISCV64Sites
import Proofs.RpcSubRISCV64Jump
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open IdxFind.RISCV64 (put5 put6 put7 put14 put15 put16 put17 put28 put29 put30 put31)
variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toRemove (e : Boundary c p s) (h : At c p s t (c.base+792))
    (in0 : t.regs.get? .x10 = some (x))
    (in1 : t.regs.get? .x11 = some (y))
    (in2 : t.regs.get? .x12 = some (c.a.now))
    (in3 : t.regs.get? .x13 = some (c.a.state+920)) :
    ∃ u, Segment c.base c.caller t (removeCallEvents c) u ∧ Held c p s u ∧ RemoveSite c x y u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  let m198 := t
  have l198 : Live c p s m198 198 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex198 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 198 m198) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 0
    rfl (put5 _ _)
  have same198 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same198] at ex198
  let m199 := advanceRegister c.base 198 m198 .x5 (0#64)
  obtain ⟨h198,l199⟩ := l198.writeReg (j:=199) e .x5 (0#64) rfl (by decide) rfl ex198
  have r198 : Recorded c (event c.base 198) m198 m199 := h198.recorded rfl
  have ex199 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 199 m199) _ (.Regidx 0) (.Regidx 6) .ADDI (0#64) 0
    rfl (put6 _ _)
  have same199 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same199] at ex199
  let m200 := advanceRegister c.base 199 m199 .x6 (0#64)
  obtain ⟨h199,l200⟩ := l199.writeReg (j:=200) e .x6 (0#64) rfl (by decide) rfl ex199
  have r199 : Recorded c (event c.base 199) m199 m200 := h199.recorded rfl
  have ex200 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 200 m200) _ (.Regidx 0) (.Regidx 7) .ADDI (0#64) 0
    rfl (put7 _ _)
  have same200 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same200] at ex200
  let m201 := advanceRegister c.base 200 m200 .x7 (0#64)
  obtain ⟨h200,l201⟩ := l200.writeReg (j:=201) e .x7 (0#64) rfl (by decide) rfl ex200
  have r200 : Recorded c (event c.base 200) m200 m201 := h200.recorded rfl
  have ex201 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 201 m201) _ (.Regidx 0) (.Regidx 14) .ADDI (0#64) 0
    rfl (put14 _ _)
  have same201 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same201] at ex201
  let m202 := advanceRegister c.base 201 m201 .x14 (0#64)
  obtain ⟨h201,l202⟩ := l201.writeReg (j:=202) e .x14 (0#64) rfl (by decide) rfl ex201
  have r201 : Recorded c (event c.base 201) m201 m202 := h201.recorded rfl
  have ex202 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 202 m202) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 0
    rfl (put15 _ _)
  have same202 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same202] at ex202
  let m203 := advanceRegister c.base 202 m202 .x15 (0#64)
  obtain ⟨h202,l203⟩ := l202.writeReg (j:=203) e .x15 (0#64) rfl (by decide) rfl ex202
  have r202 : Recorded c (event c.base 202) m202 m203 := h202.recorded rfl
  have ex203 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 203 m203) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same203 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same203] at ex203
  let m204 := advanceRegister c.base 203 m203 .x16 (0#64)
  obtain ⟨h203,l204⟩ := l203.writeReg (j:=204) e .x16 (0#64) rfl (by decide) rfl ex203
  have r203 : Recorded c (event c.base 203) m203 m204 := h203.recorded rfl
  have ex204 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 204 m204) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 0
    rfl (put17 _ _)
  have same204 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same204] at ex204
  let m205 := advanceRegister c.base 204 m204 .x17 (0#64)
  obtain ⟨h204,l205⟩ := l204.writeReg (j:=205) e .x17 (0#64) rfl (by decide) rfl ex204
  have r204 : Recorded c (event c.base 204) m204 m205 := h204.recorded rfl
  have ex205 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 205 m205) _ (.Regidx 0) (.Regidx 28) .ADDI (0#64) 0
    rfl (put28 _ _)
  have same205 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same205] at ex205
  let m206 := advanceRegister c.base 205 m205 .x28 (0#64)
  obtain ⟨h205,l206⟩ := l205.writeReg (j:=206) e .x28 (0#64) rfl (by decide) rfl ex205
  have r205 : Recorded c (event c.base 205) m205 m206 := h205.recorded rfl
  have ex206 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 206 m206) _ (.Regidx 0) (.Regidx 29) .ADDI (0#64) 0
    rfl (put29 _ _)
  have same206 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same206] at ex206
  let m207 := advanceRegister c.base 206 m206 .x29 (0#64)
  obtain ⟨h206,l207⟩ := l206.writeReg (j:=207) e .x29 (0#64) rfl (by decide) rfl ex206
  have r206 : Recorded c (event c.base 206) m206 m207 := h206.recorded rfl
  have ex207 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 207 m207) _ (.Regidx 0) (.Regidx 30) .ADDI (0#64) 0
    rfl (put30 _ _)
  have same207 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same207] at ex207
  let m208 := advanceRegister c.base 207 m207 .x30 (0#64)
  obtain ⟨h207,l208⟩ := l207.writeReg (j:=208) e .x30 (0#64) rfl (by decide) rfl ex207
  have r207 : Recorded c (event c.base 207) m207 m208 := h207.recorded rfl
  have ex208 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 208 m208) _ (.Regidx 0) (.Regidx 31) .ADDI (0#64) 0
    rfl (put31 _ _)
  have same208 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same208] at ex208
  let m209 := advanceRegister c.base 208 m208 .x31 (0#64)
  obtain ⟨h208,l209⟩ := l208.writeReg (j:=209) e .x31 (0#64) rfl (by decide) rfl ex208
  have r208 : Recorded c (event c.base 208) m208 m209 := h208.recorded rfl
  obtain ⟨call,stable⟩ := transferRemove e l209
  let u := enterRemove c.base m209
  have run : Recorded c (event c.base 209) m209 u := call.recorded rfl
  have known1 : u.regs.get? .x1 = some c.removeRet := by
    unfold u enterRemove
    rw [read_put_other _ _ _ _ (by decide),read_put,linkRemove]
    rfl
  have known2 : u.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known10 : u.regs.get? .x10 = some (x) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known11 : u.regs.get? .x11 = some (y) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known12 : u.regs.get? .x12 = some (c.a.now) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known13 : u.regs.get? .x13 = some (c.a.state+920) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known5 : u.regs.get? .x5 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known6 : u.regs.get? .x6 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known7 : u.regs.get? .x7 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known14 : u.regs.get? .x14 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known15 : u.regs.get? .x15 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known16 : u.regs.get? .x16 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known17 : u.regs.get? .x17 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known28 : u.regs.get? .x28 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known29 : u.regs.get? .x29 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known30 : u.regs.get? .x30 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have known31 : u.regs.get? .x31 = some (0#64) := by
    simp (disch := decide) only [u,enterRemove_other,m209,m208,m207,m206,m205,m204,m203,m202,m201,m200,m199,m198,advance_known,advance_other,h.stack,in0,in1,in2,in3]
  have init : ScoreInvalid.RISCV64.Initialized u := by
    intro i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by bv_omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,known31⟩
    · exact ⟨_,known1⟩
    · exact ⟨_,known2⟩
    · obtain ⟨w,hw⟩ := e.gprs 3
      exact ⟨w,(stable.registers .x3 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 4
      exact ⟨w,(stable.registers .x4 (by decide) (by decide) (by decide)).trans hw⟩
    · exact ⟨_,known5⟩
    · exact ⟨_,known6⟩
    · exact ⟨_,known7⟩
    · obtain ⟨w,hw⟩ := e.gprs 8
      exact ⟨w,(stable.registers .x8 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 9
      exact ⟨w,(stable.registers .x9 (by decide) (by decide) (by decide)).trans hw⟩
    · exact ⟨_,known10⟩
    · exact ⟨_,known11⟩
    · exact ⟨_,known12⟩
    · exact ⟨_,known13⟩
    · exact ⟨_,known14⟩
    · exact ⟨_,known15⟩
    · exact ⟨_,known16⟩
    · exact ⟨_,known17⟩
    · obtain ⟨w,hw⟩ := e.gprs 18
      exact ⟨w,(stable.registers .x18 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 19
      exact ⟨w,(stable.registers .x19 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 20
      exact ⟨w,(stable.registers .x20 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 21
      exact ⟨w,(stable.registers .x21 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 22
      exact ⟨w,(stable.registers .x22 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 23
      exact ⟨w,(stable.registers .x23 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 24
      exact ⟨w,(stable.registers .x24 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 25
      exact ⟨w,(stable.registers .x25 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 26
      exact ⟨w,(stable.registers .x26 (by decide) (by decide) (by decide)).trans hw⟩
    · obtain ⟨w,hw⟩ := e.gprs 27
      exact ⟨w,(stable.registers .x27 (by decide) (by decide) (by decide)).trans hw⟩
    · exact ⟨_,known28⟩
    · exact ⟨_,known29⟩
    · exact ⟨_,known30⟩
    · exact ⟨_,known31⟩
  exact ⟨u,(r198 (r199 (r200 (r201 (r202 (r203 (r204 (r205 (r206 (r207 (r208 (run (.done _))))))))))))),⟨stable,h.frame,h.saved⟩,⟨read_put _ _ _,known2,known1,known10,known11,known12,known13,init⟩,fun _ _ => rfl,fun _ _ => rfl⟩

end Libp2p.RpcSub.RISCV64
