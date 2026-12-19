import Proofs.FanoutMaintainRISCV64Reset
import Proofs.FanoutMaintainChange
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem nextCell (a : Args) (j : Nat) :
    a.flags j + word a.q.stride = a.flags (j+1) := by
  simp only [Args.flags,Candidates.entry,initial,Candidates.word,Nat.mul_succ,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem clearOne (e : Boundary c p s) {j : Nat} (h : ClearAt c p s t j) (lt : j < c.a.q.count) :
    ∃ u, Segment c.base c.caller t (clearEvents c j) u ∧ ClearAt c p s u (j+1) := by
  have nz : word (c.a.q.count-j) ≠ 0#64 := by
    have := e.geometry.count
    intro eq
    have z := congrArg BitVec.toNat eq
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at z
    change c.a.q.count-j = 0 at z
    omega
  have down : word (c.a.q.count-j) - 1 = word (c.a.q.count-(j+1)) := by
    apply (BitVec.add_left_inj 1).mp
    rw [BitVec.sub_add_cancel,succWord,show c.a.q.count-(j+1)+1 = c.a.q.count-j by omega]
  let a := c.a.flags j
  let v := (view p t).read64 a &&& ~~~4
  have w : c.a.edit a := .inr (.inr (.inr (.inr (.inr ⟨_,lt,rfl⟩))))
  have read : c.readable a := (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,lt,rfl⟩)))))))
  have next : a + word c.a.q.stride = c.a.flags (j+1) := nextCell _ _
  have l38 : Live c p s t 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have run := (stepBranch (j:=45) (k:=39) e l38 28 (.Regidx 5) (.Regidx 0)
    .BEQ (word (c.a.q.count-j)) 0#64 rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans h.index)) rfl).1
  have no : BehaviourPenalty.RISCV64.branchTaken .BEQ (word (c.a.q.count-j)) 0#64 = false := by
    simp [BehaviourPenalty.RISCV64.branchTaken,nz]
  rw [no,if_neg (by decide)] at run
  obtain ⟨edge,l39⟩ := l38.fall (j:=39) e rfl run
  let m39 := proceed c.base 38 t
  have r38 : Recorded c (event c.base 38) t m39 := edge.recorded rfl
  let flag := (view p t).read64 a
  have p39_6 : m39.regs.get? .x6 = some (a) := by
    simp (disch := decide) only [m39,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.cursor,h.stride,a]
  have ok39 : c.access (a) 8 := (.inl ⟨rfl,read⟩)
  have value39 : loadWord p m39 (a) = flag := by
    rw [readView];rfl
  let m40 := advanceRegister c.base 39 m39 .x7 (flag)
  obtain ⟨h39,l40⟩ := l39.load (j:=40) (ptr:=a) (a:=a) (word:=flag) e
    (.Regidx 6) (.Regidx 7) 0 .x7 id rfl ok39 (e.readAligned _ _ ok39) (by change a + 0#64 = _; simp)
    (reg6 _ _ ((prepare_read (by decide)).trans p39_6)) value39 put7 rfl (by decide) rfl
  have r39 : Recorded c (event c.base 39 (some (a,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x6).map fun a => (a+0#64,8)) = _
    rw [p39_6]; simp
  have p40_7 : m40.regs.get? .x7 = some (flag) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.cursor,h.stride,a]
  have ex40 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 40 m40) _ (.Regidx 7) (.Regidx 7) .ANDI (flag) 4091
    (reg7 _ _ ((prepare_read (by decide)).trans p40_7)) (put7 _ _)
  let m41 := advanceRegister c.base 40 m40 .x7 (v)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x7 (v) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have p41_6 : m41.regs.get? .x6 = some (a) := by
    simp (disch := decide) only [m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.cursor,h.stride,a]
  have p41_7 : m41.regs.get? .x7 = some (v) := by
    simp (disch := decide) only [m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.cursor,h.stride,a]
  have ok41 : c.writable (a) := (.inr w)
  let m42 := storeAdvanced p c.base 41 m41 (a) (v)
  obtain ⟨h41,l42⟩ := l41.store (j:=42) (ptr:=a) (a:=a) (word:=v) e
    (.Regidx 7) (.Regidx 6) 0 rfl ok41 (e.writeAligned _ ok41) (by change a + 0#64 = _; simp)
    (reg6 _ _ ((prepare_read (by decide)).trans p41_6)) (reg7 _ _ ((prepare_read (by decide)).trans p41_7)) rfl
  have r41 : Recorded c (event c.base 41 (some (a,8))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x6).map fun a => (a+0#64,8)) = _
    rw [p41_6]; simp
  have p42_6 : m42.regs.get? .x6 = some (a) := by
    simp (disch := decide) only [m42,m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.cursor,h.stride,a]
  have p42_14 : m42.regs.get? .x14 = some (word c.a.q.stride) := by
    simp (disch := decide) only [m42,m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.cursor,h.stride,a]
  have ex42 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 42 m42) _ (.Regidx 6) (.Regidx 14) (.Regidx 6) .ADD (a) (word c.a.q.stride)
    (reg6 _ _ ((prepare_read (by decide)).trans p42_6)) (reg14 _ _ ((prepare_read (by decide)).trans p42_14)) (put6 _ _)
  let m43 := advanceRegister c.base 42 m42 .x6 (a + word c.a.q.stride)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x6 (a + word c.a.q.stride) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have p43_5 : m43.regs.get? .x5 = some (word (c.a.q.count-j)) := by
    simp (disch := decide) only [m43,m42,m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.cursor,h.stride,a]
  have ex43 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 43 m43) _ (.Regidx 5) (.Regidx 5) .ADDI (word (c.a.q.count-j)) 4095
    (reg5 _ _ ((prepare_read (by decide)).trans p43_5)) (put5 _ _)
  have sub : BehaviourPenalty.RISCV64.immediateResult .ADDI (word (c.a.q.count-j)) 4095 =
      word (c.a.q.count-j)-1 := by
    rw [BitVec.sub_eq_add_neg];rfl
  rw [sub] at ex43
  let m44 := advanceRegister c.base 43 m43 .x5 (word (c.a.q.count-j)-1)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x5 (word (c.a.q.count-j)-1) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  obtain ⟨jump,live⟩ := stepJump (j:=38) e l44 2097128 rfl rfl
  let u := redirect c.base 44 38 m44
  have frame : Same c p s u := by
    change Same c p s m42
    exact store_frame (t:=m41) (b:=c.base) (i:=41) (v:=v) e h.frame ok41
  have mem : view p u = (view p t).write64 a v := by
    change view p m42 = _
    unfold m42
    rw [store_view e];rfl
  refine ⟨u,(r38 (r39 (r40 (r41 (r42 (r43 (jump.recorded (data:=none) rfl (.done _)))))))),
    ⟨⟨⟨live.stable,frame,by rw [mem];exact h.saved.edit e w _⟩,live.pc,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact h.data.clear e.geometry lt⟩⟩
  all_goals simp (disch := decide) only [u,m44,m43,m42,m41,m40,m39,advance_known,advance_other,store_other,redirected,proceeded,h.peers,h.column,h.transfer,h.list,h.stride,h.stack,h.stop,down,next,id]

end Libp2p.FanoutMaintain.RISCV64
