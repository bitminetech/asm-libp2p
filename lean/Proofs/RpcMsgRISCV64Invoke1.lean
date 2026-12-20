import Proofs.RpcMsgRISCV64Shield
import Models.RpcMsgRISCV64Sites
import Proofs.RpcMsgRISCV64Jump
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open IdxFind.RISCV64 (put5 put6 put7 put12 put13 put14 put15 put16 put17 put28 put29 put30 put31)
variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem toFind (e : Boundary c p s) (h : At c p s t (c.base+384))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+192))
    (in2 : t.regs.get? .x12 = some (c.frame+464)) :
    ∃ u, Segment c.base c.caller t (findCallEvents c) u ∧ Held c p s u ∧ FindSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  have l : Live c p s t 96 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  obtain ⟨call,stable⟩ := transferFind e l
  let u := enterFind c.base t
  have run : Recorded c (event c.base 96) t u := call.recorded rfl
  have site : FindSite c u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_,?_⟩
    · simp (disch := decide) only [u,enterFind_other,h.stack]
    · unfold u enterFind
      rw [read_put_other _ _ _ _ (by decide),read_put,linkFind]
      rfl
    all_goals simp (disch := decide) only [u,enterFind_other,in0,in1,in2]
  exact ⟨u,run (.done _),⟨stable,h.frame,h.saved⟩,site,fun _ _ => rfl,fun _ _ => rfl⟩

theorem toInvalid (e : Boundary c p s) (h : At c p s t (c.base+488))
    (in0 : t.regs.get? .x10 = some (c.a.state))
    (in1 : t.regs.get? .x11 = some (c.frame+96)) :
    ∃ u, Segment c.base c.caller t (invalidCallEvents c) u ∧ Held c p s u ∧ InvalidSite c u ∧
    Untouched c.a (view p t) (view p u) ∧ Beyond c (view p t) (view p u) := by
  let m122 := t
  have l122 : Live c p s m122 122 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex122 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 122 m122) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 0
    rfl (put5 _ _)
  have same122 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same122] at ex122
  let m123 := advanceRegister c.base 122 m122 .x5 (0#64)
  obtain ⟨h122,l123⟩ := l122.writeReg (j:=123) e .x5 (0#64) rfl (by decide) rfl ex122
  have r122 : Recorded c (event c.base 122) m122 m123 := h122.recorded rfl
  have ex123 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 123 m123) _ (.Regidx 0) (.Regidx 6) .ADDI (0#64) 0
    rfl (put6 _ _)
  have same123 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same123] at ex123
  let m124 := advanceRegister c.base 123 m123 .x6 (0#64)
  obtain ⟨h123,l124⟩ := l123.writeReg (j:=124) e .x6 (0#64) rfl (by decide) rfl ex123
  have r123 : Recorded c (event c.base 123) m123 m124 := h123.recorded rfl
  have ex124 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 124 m124) _ (.Regidx 0) (.Regidx 7) .ADDI (0#64) 0
    rfl (put7 _ _)
  have same124 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same124] at ex124
  let m125 := advanceRegister c.base 124 m124 .x7 (0#64)
  obtain ⟨h124,l125⟩ := l124.writeReg (j:=125) e .x7 (0#64) rfl (by decide) rfl ex124
  have r124 : Recorded c (event c.base 124) m124 m125 := h124.recorded rfl
  have ex125 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 125 m125) _ (.Regidx 0) (.Regidx 12) .ADDI (0#64) 0
    rfl (put12 _ _)
  have same125 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same125] at ex125
  let m126 := advanceRegister c.base 125 m125 .x12 (0#64)
  obtain ⟨h125,l126⟩ := l125.writeReg (j:=126) e .x12 (0#64) rfl (by decide) rfl ex125
  have r125 : Recorded c (event c.base 125) m125 m126 := h125.recorded rfl
  have ex126 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 126 m126) _ (.Regidx 0) (.Regidx 13) .ADDI (0#64) 0
    rfl (put13 _ _)
  have same126 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same126] at ex126
  let m127 := advanceRegister c.base 126 m126 .x13 (0#64)
  obtain ⟨h126,l127⟩ := l126.writeReg (j:=127) e .x13 (0#64) rfl (by decide) rfl ex126
  have r126 : Recorded c (event c.base 126) m126 m127 := h126.recorded rfl
  have ex127 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 127 m127) _ (.Regidx 0) (.Regidx 14) .ADDI (0#64) 0
    rfl (put14 _ _)
  have same127 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same127] at ex127
  let m128 := advanceRegister c.base 127 m127 .x14 (0#64)
  obtain ⟨h127,l128⟩ := l127.writeReg (j:=128) e .x14 (0#64) rfl (by decide) rfl ex127
  have r127 : Recorded c (event c.base 127) m127 m128 := h127.recorded rfl
  have ex128 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 128 m128) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 0
    rfl (put15 _ _)
  have same128 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same128] at ex128
  let m129 := advanceRegister c.base 128 m128 .x15 (0#64)
  obtain ⟨h128,l129⟩ := l128.writeReg (j:=129) e .x15 (0#64) rfl (by decide) rfl ex128
  have r128 : Recorded c (event c.base 128) m128 m129 := h128.recorded rfl
  have ex129 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 129 m129) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same129 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same129] at ex129
  let m130 := advanceRegister c.base 129 m129 .x16 (0#64)
  obtain ⟨h129,l130⟩ := l129.writeReg (j:=130) e .x16 (0#64) rfl (by decide) rfl ex129
  have r129 : Recorded c (event c.base 129) m129 m130 := h129.recorded rfl
  have ex130 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 130 m130) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 0
    rfl (put17 _ _)
  have same130 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same130] at ex130
  let m131 := advanceRegister c.base 130 m130 .x17 (0#64)
  obtain ⟨h130,l131⟩ := l130.writeReg (j:=131) e .x17 (0#64) rfl (by decide) rfl ex130
  have r130 : Recorded c (event c.base 130) m130 m131 := h130.recorded rfl
  have ex131 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 131 m131) _ (.Regidx 0) (.Regidx 28) .ADDI (0#64) 0
    rfl (put28 _ _)
  have same131 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same131] at ex131
  let m132 := advanceRegister c.base 131 m131 .x28 (0#64)
  obtain ⟨h131,l132⟩ := l131.writeReg (j:=132) e .x28 (0#64) rfl (by decide) rfl ex131
  have r131 : Recorded c (event c.base 131) m131 m132 := h131.recorded rfl
  have ex132 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 132 m132) _ (.Regidx 0) (.Regidx 29) .ADDI (0#64) 0
    rfl (put29 _ _)
  have same132 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same132] at ex132
  let m133 := advanceRegister c.base 132 m132 .x29 (0#64)
  obtain ⟨h132,l133⟩ := l132.writeReg (j:=133) e .x29 (0#64) rfl (by decide) rfl ex132
  have r132 : Recorded c (event c.base 132) m132 m133 := h132.recorded rfl
  have ex133 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 133 m133) _ (.Regidx 0) (.Regidx 30) .ADDI (0#64) 0
    rfl (put30 _ _)
  have same133 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same133] at ex133
  let m134 := advanceRegister c.base 133 m133 .x30 (0#64)
  obtain ⟨h133,l134⟩ := l133.writeReg (j:=134) e .x30 (0#64) rfl (by decide) rfl ex133
  have r133 : Recorded c (event c.base 133) m133 m134 := h133.recorded rfl
  have ex134 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 134 m134) _ (.Regidx 0) (.Regidx 31) .ADDI (0#64) 0
    rfl (put31 _ _)
  have same134 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same134] at ex134
  let m135 := advanceRegister c.base 134 m134 .x31 (0#64)
  obtain ⟨h134,l135⟩ := l134.writeReg (j:=135) e .x31 (0#64) rfl (by decide) rfl ex134
  have r134 : Recorded c (event c.base 134) m134 m135 := h134.recorded rfl
  obtain ⟨call,stable⟩ := transferInvalid e l135
  let u := enterInvalid c.base m135
  have run : Recorded c (event c.base 135) m135 u := call.recorded rfl
  have known1 : u.regs.get? .x1 = some c.invalidRet := by
    unfold u enterInvalid
    rw [read_put_other _ _ _ _ (by decide),read_put,linkInvalid]
    rfl
  have known2 : u.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known10 : u.regs.get? .x10 = some (c.a.state) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known11 : u.regs.get? .x11 = some (c.frame+96) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known5 : u.regs.get? .x5 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known6 : u.regs.get? .x6 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known7 : u.regs.get? .x7 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known12 : u.regs.get? .x12 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known13 : u.regs.get? .x13 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known14 : u.regs.get? .x14 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known15 : u.regs.get? .x15 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known16 : u.regs.get? .x16 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known17 : u.regs.get? .x17 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known28 : u.regs.get? .x28 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known29 : u.regs.get? .x29 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known30 : u.regs.get? .x30 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
  have known31 : u.regs.get? .x31 = some (0#64) := by
    simp (disch := decide) only [u,enterInvalid_other,m135,m134,m133,m132,m131,m130,m129,m128,m127,m126,m125,m124,m123,m122,advance_known,advance_other,h.stack,in0,in1]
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
  exact ⟨u,(r122 (r123 (r124 (r125 (r126 (r127 (r128 (r129 (r130 (r131 (r132 (r133 (r134 (run (.done _))))))))))))))),⟨stable,h.frame,h.saved⟩,⟨read_put _ _ _,known2,known1,known10,known11,init⟩,fun _ _ => rfl,fun _ _ => rfl⟩

end Libp2p.RpcMsg.RISCV64
