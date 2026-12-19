import Proofs.FanoutMaintainRISCV64Address
import Proofs.FanoutMaintainRebuild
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

structure KeepAt (c : Call) (p : Mapping) (s t : Machine) (j : Nat) : Prop extends At c p s t (c.base+184) (goal c.a.q) where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  stride : t.regs.get? .x14 = some (word (c.a.q.stride))
  stop : t.regs.get? .x15 = some (word ((retained c.a.q).length))
  index : t.regs.get? .x5 = some (word (j))
  data : Rebuild c.a (keptAt c.a.q j) (view p t)

theorem Live.keptItem {j : Nat} (l : Live c p s t 49) (e : Boundary c p s) (hk : j < c.a.q.count)
    (pointer : t.regs.get? .x6 = some (c.a.item j))
    (value : (view p t).read32 (c.a.item j) = survivor c.a.q j) :
    let n := advanceRegister c.base 49 t .x6 ((survivor c.a.q j).setWidth 64)
    Edge c 49 t n ∧ Live c p s n 50 := by
  apply l.writeReg e .x6 _ rfl (by decide) rfl
  let m := prepared c.base 49 t
  have st : Stable p s m := l.stable.put .nextPC _ rfl
  have grant : c.access (c.a.item j) 4 := .inr ⟨rfl,j,hk,rfl⟩
  obtain ⟨status,mode,h1,h2,h3,h4⟩ := e.dataProfile m st
  have ram := Candidates.RISCV64.OnBoard.phase_vmem_from_RAM (.Regidx 6) status mode h1 h2 h3 h4
    (e.read m st _ 4 grant).ordinary (e.readAligned _ _ grant)
    (reg6 m _ ((prepare_read (by decide)).trans pointer))
    (show c.a.item j + sign_extend (m:=64) (0#12) = c.a.item j by
      change c.a.item j + 0#64 = _
      simp) (e.readUnmasked m st _ 4 grant)
  have data : mappedBytes (p.view m) (c.a.item j) 4 = survivor c.a.q j := (peerView p t _).trans value
  rw [data] at ram
  exact execute_load32 m _ _ _ _ (put6 m _) ram


theorem visitKept (e : Boundary c p s) {j : Nat} (h : KeepAt c p s t j) (lt : j < (retained c.a.q).length) :
    ∃ u, Segment c.base c.caller t (keepEvents c j) u ∧ KeepAt c p s u (j+1) := by
  let k := survivor c.a.q j
  let a := c.a.flags k.toNat
  have bound : j < c.a.q.count := Nat.lt_of_lt_of_le lt (retained_bound c.a.q)
  have fit : k.toNat < c.a.q.count := kept_bound e.geometry.valid lt
  have w : c.a.edit a := .inr (.inr (.inr (.inr (.inr ⟨_,fit,rfl⟩))))
  have ok : c.writable a := .inr w
  have read : c.readable a := .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_,fit,rfl⟩))))))
  have below : (word j).toNat < (word ((retained c.a.q).length)).toNat := by
    have := e.geometry.count
    have := retained_bound c.a.q
    simp only [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
      Nat.mod_eq_of_lt (show (retained c.a.q).length < 2^64 by omega)]
    exact lt
  have item : (view p t).read32 (c.a.item j) = k := h.data.item lt
  let v := (view p t).read64 a ||| 4
  have mark := h.data.keep e.geometry lt
  let m46 := t
  have l46 : Live c p s m46 46 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have run := (stepBranch (j:=57) (k:=47) e l46 44 (.Regidx 5) (.Regidx 15)
    .BGEU (word j) (word ((retained c.a.q).length)) rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans h.index))
    (reg15 _ _ ((prepare_read (by decide)).trans h.stop))).1
  rw [carry,if_neg (by rw [decide_eq_true_eq];exact Nat.not_le.mpr below)] at run
  obtain ⟨edge,l47⟩ := l46.fall (j:=47) e rfl run
  let m47 := proceed c.base 46 m46
  have r46 : Recorded c (event c.base 46) m46 m47 := edge.recorded rfl
  have p47_5 : m47.regs.get? .x5 = some (word j) := by
    simp (disch := decide) only [m47,advance_known,advance_other,store_other,redirected,proceeded,m46,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex47 := BehaviourPenalty.RISCV64.execute_shift (prepared c.base 47 m47) _ (.Regidx 5) (.Regidx 6) .SLLI (word j) 2
    (reg5 _ _ ((prepare_read (by decide)).trans p47_5)) (put6 _ _)
  let m48 := advanceRegister c.base 47 m47 .x6 (word j <<< (2 : Nat))
  obtain ⟨h47,l48⟩ := l47.writeReg (j:=48) e .x6 (word j <<< (2 : Nat)) rfl (by decide) rfl ex47
  have r47 : Recorded c (event c.base 47) m47 m48 := h47.recorded rfl
  have p48_13 : m48.regs.get? .x13 = some (c.a.list) := by
    simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,m46,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have p48_6 : m48.regs.get? .x6 = some (word j <<< (2 : Nat)) := by
    simp (disch := decide) only [m48,m47,advance_known,advance_other,store_other,redirected,proceeded,m46,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex48 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 48 m48) _ (.Regidx 13) (.Regidx 6) (.Regidx 6) .ADD (c.a.list) (word j <<< (2 : Nat))
    (reg13 _ _ ((prepare_read (by decide)).trans p48_13)) (reg6 _ _ ((prepare_read (by decide)).trans p48_6)) (put6 _ _)
  let m49 := advanceRegister c.base 48 m48 .x6 (c.a.list + (word j <<< (2 : Nat)))
  obtain ⟨h48,l49⟩ := l48.writeReg (j:=49) e .x6 (c.a.list + (word j <<< (2 : Nat))) rfl (by decide) rfl ex48
  have r48 : Recorded c (event c.base 48) m48 m49 := h48.recorded rfl
  have ptr : m49.regs.get? .x6 = some (c.a.item j) := by
    rw [show c.a.item j = c.a.list + (word j <<< (2 : Nat)) by rw [listOffset];rfl]
    exact advance_known _ _ _ _ _ (by decide)
  let m50 := advanceRegister c.base 49 m49 .x6 (k.setWidth 64)
  obtain ⟨h49,l50⟩ := l49.keptItem (j:=j) e bound ptr item
  have r49 : Recorded c (event c.base 49 (some (c.a.item j,4))) m49 m50 := by
    apply h49.recorded
    change event c.base 49 ((m49.regs.get? .x6).map fun a => (a+0#64,4)) = _
    rw [ptr]; simp
  have lhs : m50.regs.get? .x6 = some (k.setWidth 64) := advance_known _ _ _ _ _ (by decide)
  have rhs : m50.regs.get? .x14 = some (word c.a.q.stride) := by
    simp (disch := decide) only [m50,m49,m48,m47,m46,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex50 := ShellSize.RISCV64.execute_multiply (prepared c.base 50 m50) (.Regidx 6) (.Regidx 14) (.Regidx 6) _ _ _
    (reg6 _ _ ((prepare_read (by decide)).trans lhs)) (reg14 _ _ ((prepare_read (by decide)).trans rhs)) (put6 _ _)
  let m51 := advanceRegister c.base 50 m50 .x6 (k.setWidth 64 * word c.a.q.stride)
  obtain ⟨h50,l51⟩ := l50.writeReg (j:=51) e .x6 (k.setWidth 64 * word c.a.q.stride) rfl (by decide) rfl ex50
  have r50 : Recorded c (event c.base 50) m50 m51 := h50.recorded rfl
  have p51_11 : m51.regs.get? .x11 = some (c.a.column) := by
    simp (disch := decide) only [m51,advance_known,advance_other,store_other,redirected,proceeded,m50,m49,m48,m47,m46,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have p51_6 : m51.regs.get? .x6 = some (k.setWidth 64 * word c.a.q.stride) := by
    simp (disch := decide) only [m51,advance_known,advance_other,store_other,redirected,proceeded,m50,m49,m48,m47,m46,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex51 := BehaviourPenalty.RISCV64.execute_register (prepared c.base 51 m51) _ (.Regidx 11) (.Regidx 6) (.Regidx 6) .ADD (c.a.column) (k.setWidth 64 * word c.a.q.stride)
    (reg11 _ _ ((prepare_read (by decide)).trans p51_11)) (reg6 _ _ ((prepare_read (by decide)).trans p51_6)) (put6 _ _)
  let m52 := advanceRegister c.base 51 m51 .x6 (c.a.column + k.setWidth 64 * word c.a.q.stride)
  obtain ⟨h51,l52⟩ := l51.writeReg (j:=52) e .x6 (c.a.column + k.setWidth 64 * word c.a.q.stride) rfl (by decide) rfl ex51
  have r51 : Recorded c (event c.base 51) m51 m52 := h51.recorded rfl
  have flag : m52.regs.get? .x6 = some a := by
    unfold a
    rw [← lookup]
    exact advance_known _ _ _ _ _ (by decide)
  have p52_6 : m52.regs.get? .x6 = some (a) := by
    exact flag
  have ok52 : c.access (a) 8 := (.inl ⟨rfl,read⟩)
  have value52 : loadWord p m52 (a) = (view p t).read64 a := by
    rw [readView];rfl
  let m53 := advanceRegister c.base 52 m52 .x7 ((view p t).read64 a)
  obtain ⟨h52,l53⟩ := l52.load (j:=53) (ptr:=a) (a:=a) (word:=(view p t).read64 a) e
    (.Regidx 6) (.Regidx 7) 0 .x7 id rfl ok52 (e.readAligned _ _ ok52) (by change a + 0#64 = _; simp)
    (reg6 _ _ ((prepare_read (by decide)).trans p52_6)) value52 put7 rfl (by decide) rfl
  have r52 : Recorded c (event c.base 52 (some (a,8))) m52 m53 := by
    apply h52.recorded
    change event c.base 52 ((m52.regs.get? .x6).map fun a => (a+0#64,8)) = _
    rw [p52_6]; simp
  have p53_7 : m53.regs.get? .x7 = some ((view p t).read64 a) := by
    simp (disch := decide) only [m53,flag,m52,advance_known,advance_other,store_other,redirected,proceeded,flag,m51,m50,m49,m48,m47,m46,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex53 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 53 m53) _ (.Regidx 7) (.Regidx 7) .ORI ((view p t).read64 a) 4
    (reg7 _ _ ((prepare_read (by decide)).trans p53_7)) (put7 _ _)
  let m54 := advanceRegister c.base 53 m53 .x7 (v)
  obtain ⟨h53,l54⟩ := l53.writeReg (j:=54) e .x7 (v) rfl (by decide) rfl ex53
  have r53 : Recorded c (event c.base 53) m53 m54 := h53.recorded rfl
  have p54_6 : m54.regs.get? .x6 = some (a) := by
    simp (disch := decide) only [m54,m53,advance_other,flag]
  have p54_7 : m54.regs.get? .x7 = some (v) := by
    simp (disch := decide) only [m54,m53,flag,m52,advance_known,advance_other,store_other,redirected,proceeded,flag,m51,m50,m49,m48,m47,m46,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ok54 : c.writable (a) := ok
  let m55 := storeAdvanced p c.base 54 m54 (a) (v)
  obtain ⟨h54,l55⟩ := l54.store (j:=55) (ptr:=a) (a:=a) (word:=v) e
    (.Regidx 7) (.Regidx 6) 0 rfl ok54 (e.writeAligned _ ok54) (by change a + 0#64 = _; simp)
    (reg6 _ _ ((prepare_read (by decide)).trans p54_6)) (reg7 _ _ ((prepare_read (by decide)).trans p54_7)) rfl
  have r54 : Recorded c (event c.base 54 (some (a,8))) m54 m55 := by
    apply h54.recorded
    change event c.base 54 ((m54.regs.get? .x6).map fun a => (a+0#64,8)) = _
    rw [p54_6]; simp
  have p55_5 : m55.regs.get? .x5 = some (word j) := by
    simp (disch := decide) only [m55,m54,m53,m52,advance_known,advance_other,store_other,redirected,proceeded,flag,m51,m50,m49,m48,m47,m46,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id]
  have ex55 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 55 m55) _ (.Regidx 5) (.Regidx 5) .ADDI (word j) 1
    (reg5 _ _ ((prepare_read (by decide)).trans p55_5)) (put5 _ _)
  let m56 := advanceRegister c.base 55 m55 .x5 (word j+1)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x5 (word j+1) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  obtain ⟨jump,live⟩ := stepJump (j:=46) e l56 2097112 rfl rfl
  let u := redirect c.base 56 46 m56
  have frame : Same c p s u := by
    change Same c p s m55
    exact store_frame (t:=m54) (b:=c.base) (i:=54) (v:=v) e h.frame ok
  have mem : view p u = (view p t).write64 a v := by
    change view p m55 = _
    unfold m55
    rw [store_view e];rfl
  refine ⟨u,(r46 (r47 (r48 (r49 (r50 (r51 (r52 (r53 (r54 (r55 (jump.recorded (data:=none) rfl (.done _)))))))))))),
    ⟨⟨⟨live.stable,frame,by rw [mem]; exact h.saved.edit e w v⟩,live.pc,?_⟩,
      ?_,?_,?_,?_,?_,?_,?_,by rw [mem];exact mark⟩⟩
  all_goals simp (disch := decide) only [u,m56,m55,m54,m53,m52,m51,m50,m49,m48,m47,m46,advance_known,advance_other,store_other,redirected,proceeded,h.index,h.stop,h.stride,h.column,h.list,h.peers,h.transfer,h.stack,id,succWord]

end Libp2p.FanoutMaintain.RISCV64
