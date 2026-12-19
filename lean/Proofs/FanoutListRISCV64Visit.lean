import Proofs.FanoutListRISCV64Address
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 430000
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
  have read : c.readable a := .inr (.inr (.inr ⟨_,fit,rfl⟩))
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
  let m38 := t
  have l38 : Live c p s m38 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have run := (stepBranch (j:=49) (k:=39) e l38 44 (.Regidx 5) (.Regidx 15)
    .BGEU (word j) (word (limit c.a.q)) rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans h.index))
    (reg15 _ _ ((prepare_read (by decide)).trans h.stop))).1
  rw [carry,if_neg (by rw [decide_eq_true_eq];exact Nat.not_le.mpr below)] at run
  obtain ⟨edge,l39⟩ := l38.fall (j:=39) e rfl run
  let m39 := proceed c.base 38 m38
  have r38 : Recorded c (event c.base 38) m38 m39 := edge.recorded rfl
  have p39_5 : m39.regs.get? .x5 = some (word j) := by
    simp (disch := decide) only [m39,advance_known,advance_other,store_other,redirected,proceeded,m38,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex39 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 39 m39) _ (.Regidx 5) (.Regidx 6) .SLLI (word j) 2
    (reg5 _ _ ((prepare_read (by decide)).trans p39_5)) (put6 _ _)
  let m40 := advanceRegister c.base 39 m39 .x6 (word j <<< (2 : Nat))
  obtain ⟨h39,l40⟩ := l39.writeReg (j:=40) e .x6 (word j <<< (2 : Nat)) rfl (by decide) rfl ex39
  have r39 : Recorded c (event c.base 39) m39 m40 := h39.recorded rfl
  have p40_13 : m40.regs.get? .x13 = some (c.a.list) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,m38,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have p40_6 : m40.regs.get? .x6 = some (word j <<< (2 : Nat)) := by
    simp (disch := decide) only [m40,m39,advance_known,advance_other,store_other,redirected,proceeded,m38,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex40 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 40 m40) _ (.Regidx 13) (.Regidx 6) (.Regidx 6) .ADD (c.a.list) (word j <<< (2 : Nat))
    (reg13 _ _ ((prepare_read (by decide)).trans p40_13)) (reg6 _ _ ((prepare_read (by decide)).trans p40_6)) (put6 _ _)
  let m41 := advanceRegister c.base 40 m40 .x6 (c.a.list + (word j <<< (2 : Nat)))
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x6 (c.a.list + (word j <<< (2 : Nat))) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  have ptr : m41.regs.get? .x6 = some (c.a.item j) := by
    rw [show c.a.item j = c.a.list + (word j <<< (2 : Nat)) by rw [listOffset];rfl]
    exact advance_known _ _ _ _ _ (by decide)
  let m42 := advanceRegister c.base 41 m41 .x6 (k.setWidth 64)
  obtain ⟨h41,l42⟩ := l41.item (j:=j) e bound ptr item
  have r41 : Recorded c (event c.base 41 (some (c.a.item j,4))) m41 m42 := by
    apply h41.recorded
    change event c.base 41 ((m41.regs.get? .x6).map fun a => (a+0#64,4)) = _
    rw [ptr]; simp
  have lhs : m42.regs.get? .x6 = some (k.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have rhs : m42.regs.get? .x14 = some (word c.a.q.stride) := by
    simp (disch := decide) only [m42,m41,m40,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex42 := ShellSize.RISCV64.execute_multiply (prepared c.base 42 m42) (.Regidx 6) (.Regidx 14) (.Regidx 6) _ _ _
    (reg6 _ _ ((prepare_read (by decide)).trans lhs)) (reg14 _ _ ((prepare_read (by decide)).trans rhs)) (put6 _ _)
  let m43 := advanceRegister c.base 42 m42 .x6 (k.setWidth 64 * word c.a.q.stride)
  obtain ⟨h42,l43⟩ := l42.writeReg (j:=43) e .x6 (k.setWidth 64 * word c.a.q.stride) rfl (by decide) rfl ex42
  have r42 : Recorded c (event c.base 42) m42 m43 := h42.recorded rfl
  have p43_11 : m43.regs.get? .x11 = some (c.a.column) := by
    simp (disch := decide) only [m43,advance_known,advance_other,store_other,redirected,proceeded,m42,m41,m40,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have p43_6 : m43.regs.get? .x6 = some (k.setWidth 64 * word c.a.q.stride) := by
    simp (disch := decide) only [m43,advance_known,advance_other,store_other,redirected,proceeded,m42,m41,m40,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex43 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 43 m43) _ (.Regidx 11) (.Regidx 6) (.Regidx 6) .ADD (c.a.column) (k.setWidth 64 * word c.a.q.stride)
    (reg11 _ _ ((prepare_read (by decide)).trans p43_11)) (reg6 _ _ ((prepare_read (by decide)).trans p43_6)) (put6 _ _)
  let m44 := advanceRegister c.base 43 m43 .x6 (c.a.column + k.setWidth 64 * word c.a.q.stride)
  obtain ⟨h43,l44⟩ := l43.writeReg (j:=44) e .x6 (c.a.column + k.setWidth 64 * word c.a.q.stride) rfl (by decide) rfl ex43
  have r43 : Recorded c (event c.base 43) m43 m44 := h43.recorded rfl
  have flag : m44.regs.get? .x6 = some a := by
    unfold a
    rw [← lookup]
    exact advance_known _ _ _ _ _ (by decide)
  have p44_6 : m44.regs.get? .x6 = some (a) := by
    exact flag
  have ok44 : c.access (a) 8 := (.inl ⟨rfl,read⟩)
  have value44 : loadWord p m44 (a) = (view p t).read64 a := by
    rw [readView];rfl
  let m45 := advanceRegister c.base 44 m44 .x7 ((view p t).read64 a)
  obtain ⟨h44,l45⟩ := l44.load (j:=45) (ptr:=a) (a:=a) (word:=(view p t).read64 a) e
    (.Regidx 6) (.Regidx 7) 0 .x7 id rfl ok44 (e.readAligned _ _ ok44) (by change a + 0#64 = _; simp)
    (reg6 _ _ ((prepare_read (by decide)).trans p44_6)) value44 put7 rfl (by decide) rfl
  have r44 : Recorded c (event c.base 44 (some (a,8))) m44 m45 := by
    apply h44.recorded
    change event c.base 44 ((m44.regs.get? .x6).map fun a => (a+0#64,8)) = _
    rw [p44_6]; simp
  have p45_7 : m45.regs.get? .x7 = some ((view p t).read64 a) := by
    simp (disch := decide) only [m45,flag,m44,advance_known,advance_other,store_other,redirected,proceeded,flag,m43,m42,m41,m40,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex45 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 45 m45) _ (.Regidx 7) (.Regidx 7) .ORI ((view p t).read64 a) 4
    (reg7 _ _ ((prepare_read (by decide)).trans p45_7)) (put7 _ _)
  let m46 := advanceRegister c.base 45 m45 .x7 (v)
  obtain ⟨h45,l46⟩ := l45.writeReg (j:=46) e .x7 (v) rfl (by decide) rfl ex45
  have r45 : Recorded c (event c.base 45) m45 m46 := h45.recorded rfl
  have p46_6 : m46.regs.get? .x6 = some (a) := by
    simp (disch := decide) only [m46,m45,advance_other,flag]
  have p46_7 : m46.regs.get? .x7 = some (v) := by
    simp (disch := decide) only [m46,m45,flag,m44,advance_known,advance_other,store_other,redirected,proceeded,flag,m43,m42,m41,m40,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ok46 : c.writable (a) := ok
  let m47 := storeAdvanced p c.base 46 m46 (a) (v)
  obtain ⟨h46,l47⟩ := l46.store (j:=47) (ptr:=a) (a:=a) (word:=v) e
    (.Regidx 7) (.Regidx 6) 0 rfl ok46 (e.writeAligned _ ok46) (by change a + 0#64 = _; simp)
    (reg6 _ _ ((prepare_read (by decide)).trans p46_6)) (reg7 _ _ ((prepare_read (by decide)).trans p46_7)) rfl
  have r46 : Recorded c (event c.base 46 (some (a,8))) m46 m47 := by
    apply h46.recorded
    change event c.base 46 ((m46.regs.get? .x6).map fun a => (a+0#64,8)) = _
    rw [p46_6]; simp
  have p47_5 : m47.regs.get? .x5 = some (word j) := by
    simp (disch := decide) only [m47,m46,m45,m44,advance_known,advance_other,store_other,redirected,proceeded,flag,m43,m42,m41,m40,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex47 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 47 m47) _ (.Regidx 5) (.Regidx 5) .ADDI (word j) 1
    (reg5 _ _ ((prepare_read (by decide)).trans p47_5)) (put5 _ _)
  let m48 := advanceRegister c.base 47 m47 .x5 (word j+1)
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x5 (word j+1) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  obtain ⟨jump,live⟩ := stepJump (j:=38) e l48 2097112 rfl rfl
  let u := redirect c.base 48 38 m48
  have frame : Same c p s u := by
    change Same c p s m47
    exact store_frame (t:=m46) (b:=c.base) (i:=46) (v:=v) e h.frame ok
  have mem : view p u = (view p t).write64 a v := by
    change view p m47 = _
    unfold m47
    rw [store_view e];rfl
  refine ⟨u,(r38 (r39 (r40 (r41 (r42 (r43 (r44 (r45 (r46 (r47 (jump.recorded (data:=none) rfl (.done _)))))))))))),
    ⟨⟨⟨live.stable,frame,by rw [mem]; exact h.saved.edit e w v⟩,live.pc,?_⟩,
      ?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact mark⟩⟩
  all_goals simp (disch := decide) only [u,m48,m47,m46,m45,m44,m43,m42,m41,m40,m39,m38,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id,succWord]

end Libp2p.FanoutList.RISCV64
