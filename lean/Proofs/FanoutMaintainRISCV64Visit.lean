import Proofs.FanoutMaintainRISCV64Address
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

theorem visit (e : Boundary c p s) {j : Nat} (h : MarkAt c p s t j) (lt : j < limit c.a.q) :
    ∃ u, Segment c.base c.caller t (visitEvents c j) u ∧ MarkAt c p s u (j+1) := by
  let k := permuted c.a.q j
  let a := c.a.flags k.toNat
  have bound : j < c.a.q.count := Nat.lt_of_lt_of_le lt (limit_bound c.a.q)
  have fit : k.toNat < c.a.q.count := permuted_bound e.geometry.valid lt
  have w : c.a.edit a := .inr (.inr (.inr (.inr (.inr ⟨_,fit,rfl⟩))))
  have ok : c.writable a := .inr w
  have read : c.readable a := .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,fit,rfl⟩))))))
  have below : (word j).toNat < (word (limit c.a.q)).toNat := by
    have := e.geometry.count
    have := limit_bound c.a.q
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show limit c.a.q < 2^64 by omega)]
    exact lt
  have item : (view p t).read32 (c.a.item j) = k := h.data.2.1 _ lt
  let v := (view p t).read64 a ||| 4
  have mark : Marked c.a (j+1) ((view p t).write64 a v).read64 ((view p t).write64 a v).read32 :=
    h.data.advance e.geometry lt (RandomBlock.store_load _ _ _) (storePatch _ _ _)
  let m89 := t
  have l89 : Live c p s m89 89 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have run := (stepBranch (j:=100) (k:=90) e l89 44 (.Regidx 5) (.Regidx 15)
    .BGEU (word j) (word (limit c.a.q)) rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans h.index))
    (reg15 _ _ ((prepare_read (by decide)).trans h.stop))).1
  rw [carry,if_neg (by rw [decide_eq_true_eq];exact Nat.not_le.mpr below)] at run
  obtain ⟨edge,l90⟩ := l89.fall (j:=90) e rfl run
  let m90 := proceed c.base 89 m89
  have r89 : Recorded c (event c.base 89) m89 m90 := edge.recorded rfl
  have p90_5 : m90.regs.get? .x5 = some (word j) := by
    simp (disch := decide) only [m90,advance_known,advance_other,store_other,redirected,proceeded,m89,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex90 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 90 m90) _ (.Regidx 5) (.Regidx 6) .SLLI (word j) 2
    (reg5 _ _ ((prepare_read (by decide)).trans p90_5)) (put6 _ _)
  let m91 := advanceRegister c.base 90 m90 .x6 (word j <<< (2 : Nat))
  obtain ⟨h90,l91⟩ := l90.writeReg (j:=91) e .x6 (word j <<< (2 : Nat)) rfl (by decide) rfl ex90
  have r90 : Recorded c (event c.base 90) m90 m91 := h90.recorded rfl
  have p91_13 : m91.regs.get? .x13 = some (c.a.list) := by
    simp (disch := decide) only [m91,m90,advance_known,advance_other,store_other,redirected,proceeded,m89,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have p91_6 : m91.regs.get? .x6 = some (word j <<< (2 : Nat)) := by
    simp (disch := decide) only [m91,m90,advance_known,advance_other,store_other,redirected,proceeded,m89,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex91 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 91 m91) _ (.Regidx 13) (.Regidx 6) (.Regidx 6) .ADD (c.a.list) (word j <<< (2 : Nat))
    (reg13 _ _ ((prepare_read (by decide)).trans p91_13)) (reg6 _ _ ((prepare_read (by decide)).trans p91_6)) (put6 _ _)
  let m92 := advanceRegister c.base 91 m91 .x6 (c.a.list + (word j <<< (2 : Nat)))
  obtain ⟨h91,l92⟩ := l91.writeReg (j:=92) e .x6 (c.a.list + (word j <<< (2 : Nat))) rfl (by decide) rfl ex91
  have r91 : Recorded c (event c.base 91) m91 m92 := h91.recorded rfl
  have ptr : m92.regs.get? .x6 = some (c.a.item j) := by
    rw [show c.a.item j = c.a.list + (word j <<< (2 : Nat)) by rw [listOffset];rfl]
    exact advance_known _ _ _ _ _ (by decide)
  let m93 := advanceRegister c.base 92 m92 .x6 (k.setWidth 64)
  obtain ⟨h92,l93⟩ := l92.item (j:=j) e bound ptr item
  have r92 : Recorded c (event c.base 92 (some (c.a.item j,4))) m92 m93 := by
    apply h92.recorded
    change event c.base 92 ((m92.regs.get? .x6).map fun a => (a+0#64,4)) = _
    rw [ptr]; simp
  have lhs : m93.regs.get? .x6 = some (k.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have rhs : m93.regs.get? .x14 = some (word c.a.q.stride) := by
    simp (disch := decide) only [m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex93 := ShellSize.RISCV64.execute_multiply (prepared c.base 93 m93) (.Regidx 6) (.Regidx 14) (.Regidx 6) _ _ _
    (reg6 _ _ ((prepare_read (by decide)).trans lhs)) (reg14 _ _ ((prepare_read (by decide)).trans rhs)) (put6 _ _)
  let m94 := advanceRegister c.base 93 m93 .x6 (k.setWidth 64 * word c.a.q.stride)
  obtain ⟨h93,l94⟩ := l93.writeReg (j:=94) e .x6 (k.setWidth 64 * word c.a.q.stride) rfl (by decide) rfl ex93
  have r93 : Recorded c (event c.base 93) m93 m94 := h93.recorded rfl
  have p94_11 : m94.regs.get? .x11 = some (c.a.column) := by
    simp (disch := decide) only [m94,advance_known,advance_other,store_other,redirected,proceeded,m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have p94_6 : m94.regs.get? .x6 = some (k.setWidth 64 * word c.a.q.stride) := by
    simp (disch := decide) only [m94,advance_known,advance_other,store_other,redirected,proceeded,m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex94 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 94 m94) _ (.Regidx 11) (.Regidx 6) (.Regidx 6) .ADD (c.a.column) (k.setWidth 64 * word c.a.q.stride)
    (reg11 _ _ ((prepare_read (by decide)).trans p94_11)) (reg6 _ _ ((prepare_read (by decide)).trans p94_6)) (put6 _ _)
  let m95 := advanceRegister c.base 94 m94 .x6 (c.a.column + k.setWidth 64 * word c.a.q.stride)
  obtain ⟨h94,l95⟩ := l94.writeReg (j:=95) e .x6 (c.a.column + k.setWidth 64 * word c.a.q.stride) rfl (by decide) rfl ex94
  have r94 : Recorded c (event c.base 94) m94 m95 := h94.recorded rfl
  have flag : m95.regs.get? .x6 = some a := by
    unfold a
    rw [← lookup]
    exact advance_known _ _ _ _ _ (by decide)
  have p95_6 : m95.regs.get? .x6 = some (a) := by
    exact flag
  have ok95 : c.access (a) 8 := (.inl ⟨rfl,read⟩)
  have value95 : loadWord p m95 (a) = (view p t).read64 a := by
    rw [readView];rfl
  let m96 := advanceRegister c.base 95 m95 .x7 ((view p t).read64 a)
  obtain ⟨h95,l96⟩ := l95.load (j:=96) (ptr:=a) (a:=a) (word:=(view p t).read64 a) e
    (.Regidx 6) (.Regidx 7) 0 .x7 id rfl ok95 (e.readAligned _ _ ok95) (by change a + 0#64 = _; simp)
    (reg6 _ _ ((prepare_read (by decide)).trans p95_6)) value95 put7 rfl (by decide) rfl
  have r95 : Recorded c (event c.base 95 (some (a,8))) m95 m96 := by
    apply h95.recorded
    change event c.base 95 ((m95.regs.get? .x6).map fun a => (a+0#64,8)) = _
    rw [p95_6]; simp
  have p96_7 : m96.regs.get? .x7 = some ((view p t).read64 a) := by
    simp (disch := decide) only [m96,flag,m95,advance_known,advance_other,store_other,redirected,proceeded,flag,m94,m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex96 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 96 m96) _ (.Regidx 7) (.Regidx 7) .ORI ((view p t).read64 a) 4
    (reg7 _ _ ((prepare_read (by decide)).trans p96_7)) (put7 _ _)
  let m97 := advanceRegister c.base 96 m96 .x7 (v)
  obtain ⟨h96,l97⟩ := l96.writeReg (j:=97) e .x7 (v) rfl (by decide) rfl ex96
  have r96 : Recorded c (event c.base 96) m96 m97 := h96.recorded rfl
  have p97_6 : m97.regs.get? .x6 = some (a) := by
    simp (disch := decide) only [m97,m96,advance_other,flag]
  have p97_7 : m97.regs.get? .x7 = some (v) := by
    simp (disch := decide) only [m97,m96,flag,m95,advance_known,advance_other,store_other,redirected,proceeded,flag,m94,m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ok97 : c.writable (a) := ok
  let m98 := storeAdvanced p c.base 97 m97 (a) (v)
  obtain ⟨h97,l98⟩ := l97.store (j:=98) (ptr:=a) (a:=a) (word:=v) e
    (.Regidx 7) (.Regidx 6) 0 rfl ok97 (e.writeAligned _ ok97) (by change a + 0#64 = _; simp)
    (reg6 _ _ ((prepare_read (by decide)).trans p97_6)) (reg7 _ _ ((prepare_read (by decide)).trans p97_7)) rfl
  have r97 : Recorded c (event c.base 97 (some (a,8))) m97 m98 := by
    apply h97.recorded
    change event c.base 97 ((m97.regs.get? .x6).map fun a => (a+0#64,8)) = _
    rw [p97_6]; simp
  have p98_5 : m98.regs.get? .x5 = some (word j) := by
    simp (disch := decide) only [m98,m97,m96,m95,advance_known,advance_other,store_other,redirected,proceeded,flag,m94,m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex98 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 98 m98) _ (.Regidx 5) (.Regidx 5) .ADDI (word j) 1
    (reg5 _ _ ((prepare_read (by decide)).trans p98_5)) (put5 _ _)
  let m99 := advanceRegister c.base 98 m98 .x5 (word j+1)
  obtain ⟨h98,l99⟩ := l98.writeReg (j:=99) e .x5 (word j+1) rfl (by decide) rfl ex98
  have r98 : Recorded c (event c.base 98) m98 m99 := h98.recorded rfl
  obtain ⟨jump,live⟩ := stepJump (j:=89) e l99 2097112 rfl rfl
  let u := redirect c.base 99 89 m99
  have frame : Same c p s u := by
    change Same c p s m98
    exact store_frame (t:=m97) (b:=c.base) (i:=97) (v:=v) e h.frame ok
  have mem : view p u = (view p t).write64 a v := by
    change view p m98 = _
    unfold m98
    rw [store_view e];rfl
  refine ⟨u,(r89 (r90 (r91 (r92 (r93 (r94 (r95 (r96 (r97 (r98 (jump.recorded (data:=none) rfl (.done _)))))))))))),
    ⟨⟨⟨live.stable,frame,by rw [mem]; exact h.saved.edit e w v⟩,live.pc,?_⟩,
      ?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact mark⟩⟩
  all_goals simp (disch := decide) only [u,m99,m98,m97,m96,m95,m94,m93,m92,m91,m90,m89,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id,succWord]

end Libp2p.FanoutMaintain.RISCV64
