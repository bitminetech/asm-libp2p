import Proofs.OnUnsubscribeRISCV64Pruning
import Proofs.OnUnsubscribeRISCV64Jump
import Proofs.OnUnsubscribeRISCV64Position
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 put31)
variable {i j : Nat}

structure Removing (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) : Prop extends Held c p s t where
  rack : Pending c (view p t) i j
  prior : afterPrune c p s i j (project c.a (view p t))
  site : RemoveSite c i j t
  gprs : ScoreInvalid.RISCV64.Initialized t

structure RemoveDone (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) : Prop extends At c p s t (c.base+332) where
  rack : Pending c (view p t) i j
  prior : beforeRow c p s i (j+1) (project c.a (view p t))

theorem restored (e : Boundary c p s) (h : Stable p s u) (site : RemoveSite c i j u)
    (r5 : u.regs.get? .x5 = some 0#64)
    (r6 : u.regs.get? .x6 = some 0#64)
    (r7 : u.regs.get? .x7 = some 0#64)
    (r14 : u.regs.get? .x14 = some 0#64)
    (r15 : u.regs.get? .x15 = some 0#64)
    (r16 : u.regs.get? .x16 = some 0#64)
    (r17 : u.regs.get? .x17 = some 0#64)
    (r28 : u.regs.get? .x28 = some 0#64)
    (r29 : u.regs.get? .x29 = some 0#64)
    (r30 : u.regs.get? .x30 = some 0#64)
    (r31 : u.regs.get? .x31 = some 0#64)
    : ScoreInvalid.RISCV64.Initialized u := by
  intro r
  have all : ∀ i : BitVec 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by decide +kernel
  rcases all r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,r31⟩
  · exact ⟨_,site.link⟩
  · exact ⟨_,site.stack⟩
  · change ∃ v, u.regs.get? .x3 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 3
  · change ∃ v, u.regs.get? .x4 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 4
  · exact ⟨_,r5⟩
  · exact ⟨_,r6⟩
  · exact ⟨_,r7⟩
  · change ∃ v, u.regs.get? .x8 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 8
  · change ∃ v, u.regs.get? .x9 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 9
  · exact ⟨_,site.cell⟩
  · exact ⟨_,site.topic⟩
  · exact ⟨_,site.time⟩
  · exact ⟨_,site.scoring⟩
  · exact ⟨_,r14⟩
  · exact ⟨_,r15⟩
  · exact ⟨_,r16⟩
  · exact ⟨_,r17⟩
  · change ∃ v, u.regs.get? .x18 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 18
  · change ∃ v, u.regs.get? .x19 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 19
  · change ∃ v, u.regs.get? .x20 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 20
  · change ∃ v, u.regs.get? .x21 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 21
  · change ∃ v, u.regs.get? .x22 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 22
  · change ∃ v, u.regs.get? .x23 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 23
  · change ∃ v, u.regs.get? .x24 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 24
  · change ∃ v, u.regs.get? .x25 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 25
  · change ∃ v, u.regs.get? .x26 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 26
  · change ∃ v, u.regs.get? .x27 = some v
    rw [h.registers _ rfl (by decide) (by decide)]
    exact e.gprs 27
  · exact ⟨_,r28⟩
  · exact ⟨_,r29⟩
  · exact ⟨_,r30⟩
  · exact ⟨_,r31⟩

theorem invokeRemove (e : Boundary c p s) (h : PruneDone c p s t i j) :
    ∃ u, Segment c.base c.caller t (leaveEvents c) u ∧ Removing c p s u i j := by
  have val77 : (view p t).read64 (c.frame+32) = c.a.cell i j := by
    skip
    exact h.rack.cellPos
  have val78 : (view p t).read64 (c.frame+24) = c.a.topic i := by
    skip
    exact h.rack.place
  have val80 : (view p t).read64 (c.frame+16) = c.a.state := by
    skip
    exact h.saved.state
  let m66 := t
  have l66 : Live c p s m66 66 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have ex66 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 66 m66) _ (.Regidx 0) (.Regidx 5) .ADDI (0#64) 0
    rfl (put5 _ _)
  have same66 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same66] at ex66
  let m67 := advanceRegister c.base 66 m66 .x5 (0#64)
  obtain ⟨h66,l67⟩ := l66.writeReg (j:=67) e .x5 (0#64) rfl (by decide) rfl ex66
  have r66 : Recorded c (event c.base 66) m66 m67 := h66.recorded rfl
  have ex67 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 67 m67) _ (.Regidx 0) (.Regidx 6) .ADDI (0#64) 0
    rfl (put6 _ _)
  have same67 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same67] at ex67
  let m68 := advanceRegister c.base 67 m67 .x6 (0#64)
  obtain ⟨h67,l68⟩ := l67.writeReg (j:=68) e .x6 (0#64) rfl (by decide) rfl ex67
  have r67 : Recorded c (event c.base 67) m67 m68 := h67.recorded rfl
  have ex68 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 68 m68) _ (.Regidx 0) (.Regidx 7) .ADDI (0#64) 0
    rfl (put7 _ _)
  have same68 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same68] at ex68
  let m69 := advanceRegister c.base 68 m68 .x7 (0#64)
  obtain ⟨h68,l69⟩ := l68.writeReg (j:=69) e .x7 (0#64) rfl (by decide) rfl ex68
  have r68 : Recorded c (event c.base 68) m68 m69 := h68.recorded rfl
  have ex69 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 69 m69) _ (.Regidx 0) (.Regidx 14) .ADDI (0#64) 0
    rfl (put14 _ _)
  have same69 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same69] at ex69
  let m70 := advanceRegister c.base 69 m69 .x14 (0#64)
  obtain ⟨h69,l70⟩ := l69.writeReg (j:=70) e .x14 (0#64) rfl (by decide) rfl ex69
  have r69 : Recorded c (event c.base 69) m69 m70 := h69.recorded rfl
  have ex70 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 70 m70) _ (.Regidx 0) (.Regidx 15) .ADDI (0#64) 0
    rfl (put15 _ _)
  have same70 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same70] at ex70
  let m71 := advanceRegister c.base 70 m70 .x15 (0#64)
  obtain ⟨h70,l71⟩ := l70.writeReg (j:=71) e .x15 (0#64) rfl (by decide) rfl ex70
  have r70 : Recorded c (event c.base 70) m70 m71 := h70.recorded rfl
  have ex71 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 71 m71) _ (.Regidx 0) (.Regidx 16) .ADDI (0#64) 0
    rfl (put16 _ _)
  have same71 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same71] at ex71
  let m72 := advanceRegister c.base 71 m71 .x16 (0#64)
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x16 (0#64) rfl (by decide) rfl ex71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  have ex72 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 72 m72) _ (.Regidx 0) (.Regidx 17) .ADDI (0#64) 0
    rfl (put17 _ _)
  have same72 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same72] at ex72
  let m73 := advanceRegister c.base 72 m72 .x17 (0#64)
  obtain ⟨h72,l73⟩ := l72.writeReg (j:=73) e .x17 (0#64) rfl (by decide) rfl ex72
  have r72 : Recorded c (event c.base 72) m72 m73 := h72.recorded rfl
  have ex73 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 73 m73) _ (.Regidx 0) (.Regidx 28) .ADDI (0#64) 0
    rfl (put28 _ _)
  have same73 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same73] at ex73
  let m74 := advanceRegister c.base 73 m73 .x28 (0#64)
  obtain ⟨h73,l74⟩ := l73.writeReg (j:=74) e .x28 (0#64) rfl (by decide) rfl ex73
  have r73 : Recorded c (event c.base 73) m73 m74 := h73.recorded rfl
  have ex74 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 74 m74) _ (.Regidx 0) (.Regidx 29) .ADDI (0#64) 0
    rfl (put29 _ _)
  have same74 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same74] at ex74
  let m75 := advanceRegister c.base 74 m74 .x29 (0#64)
  obtain ⟨h74,l75⟩ := l74.writeReg (j:=75) e .x29 (0#64) rfl (by decide) rfl ex74
  have r74 : Recorded c (event c.base 74) m74 m75 := h74.recorded rfl
  have ex75 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 75 m75) _ (.Regidx 0) (.Regidx 30) .ADDI (0#64) 0
    rfl (put30 _ _)
  have same75 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same75] at ex75
  let m76 := advanceRegister c.base 75 m75 .x30 (0#64)
  obtain ⟨h75,l76⟩ := l75.writeReg (j:=76) e .x30 (0#64) rfl (by decide) rfl ex75
  have r75 : Recorded c (event c.base 75) m75 m76 := h75.recorded rfl
  have ex76 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 76 m76) _ (.Regidx 0) (.Regidx 31) .ADDI (0#64) 0
    rfl (put31 _ _)
  have same76 : BehaviourPenalty.RISCV64.immediateResult .ADDI (0#64) 0 = 0#64 := by
    change 0#64 + 0#64 = _
    simp
  rw [same76] at ex76
  let m77 := advanceRegister c.base 76 m76 .x31 (0#64)
  obtain ⟨h76,l77⟩ := l76.writeReg (j:=77) e .x31 (0#64) rfl (by decide) rfl ex76
  have r76 : Recorded c (event c.base 76) m76 m77 := h76.recorded rfl
  have p77_2 : m77.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m77,advance_known,advance_other,store_other,redirected,proceeded,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok77 : c.access (c.frame+32) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inr (.inl rfl)))))⟩)
  have value77 : loadWord p m77 (c.frame+32) = c.a.cell i j := by
    rw [readView];exact val77
  let m78 := advanceRegister c.base 77 m77 .x10 (c.a.cell i j)
  obtain ⟨h77,l78⟩ := l77.load (j:=78) (ptr:=c.frame) (a:=c.frame+32) (word:=c.a.cell i j) e
    (.Regidx 2) (.Regidx 10) 32 .x10 id rfl ok77 (e.readAligned _ _ ok77) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p77_2)) value77 put10 rfl (by decide) rfl
  have r77 : Recorded c (event c.base 77 (some (c.frame+32,8))) m77 m78 := by
    apply h77.recorded
    change event c.base 77 ((m77.regs.get? .x2).map fun a => (a+32#64,8)) = _
    rw [p77_2]; rfl
  have p78_2 : m78.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m78,advance_known,advance_other,store_other,redirected,proceeded,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok78 : c.access (c.frame+24) 8 := (.inl ⟨rfl,(.inl (.inr (.inr (.inl rfl))))⟩)
  have value78 : loadWord p m78 (c.frame+24) = c.a.topic i := by
    rw [readView];exact val78
  let m79 := advanceRegister c.base 78 m78 .x11 (c.a.topic i)
  obtain ⟨h78,l79⟩ := l78.load (j:=79) (ptr:=c.frame) (a:=c.frame+24) (word:=c.a.topic i) e
    (.Regidx 2) (.Regidx 11) 24 .x11 id rfl ok78 (e.readAligned _ _ ok78) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p78_2)) value78 put11 rfl (by decide) rfl
  have r78 : Recorded c (event c.base 78 (some (c.frame+24,8))) m78 m79 := by
    apply h78.recorded
    change event c.base 78 ((m78.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [p78_2]; rfl
  have p79_2 : m79.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m79,advance_known,advance_other,store_other,redirected,proceeded,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex79 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 79 m79) _ (.Regidx 2) (.Regidx 12) .ADDI (c.frame) 96
    (read_x2 _ _ ((prepare_read (by decide)).trans p79_2)) (put12 _ _)
  let m80 := advanceRegister c.base 79 m79 .x12 (c.frame+96)
  obtain ⟨h79,l80⟩ := l79.writeReg (j:=80) e .x12 (c.frame+96) rfl (by decide) rfl ex79
  have r79 : Recorded c (event c.base 79) m79 m80 := h79.recorded rfl
  have p80_2 : m80.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m80,advance_known,advance_other,store_other,redirected,proceeded,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ok80 : c.access (c.frame+16) 8 := (.inl ⟨rfl,(.inl (.inr (.inl rfl)))⟩)
  have value80 : loadWord p m80 (c.frame+16) = c.a.state := by
    rw [readView];exact val80
  let m81 := advanceRegister c.base 80 m80 .x13 (c.a.state)
  obtain ⟨h80,l81⟩ := l80.load (j:=81) (ptr:=c.frame) (a:=c.frame+16) (word:=c.a.state) e
    (.Regidx 2) (.Regidx 13) 16 .x13 id rfl ok80 (e.readAligned _ _ ok80) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p80_2)) value80 put13 rfl (by decide) rfl
  have r80 : Recorded c (event c.base 80 (some (c.frame+16,8))) m80 m81 := by
    apply h80.recorded
    change event c.base 80 ((m80.regs.get? .x2).map fun a => (a+16#64,8)) = _
    rw [p80_2]; rfl
  have p81_13 : m81.regs.get? .x13 = some (c.a.state) := by
    simp (disch := decide) only [m81,advance_known,advance_other,store_other,redirected,proceeded,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
  have ex81 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 81 m81) _ (.Regidx 13) (.Regidx 13) .ADDI (c.a.state) 920
    (reg13 _ _ ((prepare_read (by decide)).trans p81_13)) (put13 _ _)
  let m82 := advanceRegister c.base 81 m81 .x13 (c.a.state+920)
  obtain ⟨h81,l82⟩ := l81.writeReg (j:=82) e .x13 (c.a.state+920) rfl (by decide) rfl ex81
  have r81 : Recorded c (event c.base 81) m81 m82 := h81.recorded rfl
  obtain ⟨call,stable⟩ := transferRemove e l82
  let u := enterRemove c.base m82
  have r82 : Recorded c (event c.base 82) m82 u := call.recorded rfl
  have site : RemoveSite c i j u := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_ ,?_,?_⟩
    · simp (disch := decide) only [u,enterRemove_other,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack]
    · unfold u enterRemove
      rw [read_put_other _ _ _ _ (by decide),read_put,linkRemove]
      rfl
    all_goals simp (disch := decide) only [u,enterRemove_other,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack,id]
  refine ⟨u,?_,⟨⟨stable,h.frame,h.saved⟩,h.rack,h.prior,site,?_⟩⟩
  · exact (r66 (r67 (r68 (r69 (r70 (r71 (r72 (r73 (r74 (r75 (r76 (r77 (r78 (r79 (r80 (r81 (r82 (.done _))))))))))))))))))
  apply restored e stable site
  all_goals simp (disch := decide) only [u,enterRemove_other,m82,m81,m80,m79,m78,m77,m76,m75,m74,m73,m72,m71,m70,m69,m68,m67,m66,advance_known,advance_other,store_other,redirected,proceeded,h.stack]

end Libp2p.OnUnsubscribe.RISCV64
