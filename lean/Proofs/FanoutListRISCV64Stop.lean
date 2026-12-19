import Proofs.FanoutListRISCV64Visit
noncomputable section

namespace Libp2p.FanoutList.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure ReportAt (c : Call) (p : Mapping) (s t : Machine) : Prop extends At c p s t (c.base+196) where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  data : Ready c.a (view p t)

theorem bypass (h : Entered c p s t) (old : c.a.q.previous ≠ 0) : ReportAt c p s t := by
  refine ⟨⟨h.toHeld,?_,h.stack⟩,h.peers,h.column,h.transfer,h.list,h.fresh.saved old⟩
  simpa only [if_neg old] using h.ipAt

theorem walk (e : Boundary c p s) (h : MarkAt c p s t 0) (n : Nat) (hn : n ≤ limit c.a.q) :
    ∃ u, Segment c.base c.caller t (walkEvents c n) u ∧ MarkAt c p s u n := by
  induction n with
  | zero => exact ⟨t,.done _,h⟩
  | succ n ih =>
    obtain ⟨u,ran,arrive⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨v,step,next⟩ := visit e arrive hn
    refine ⟨v,?_,next⟩
    simpa [walkEvents,List.range_succ] using ran.append step

theorem stop (e : Boundary c p s) (h : MarkAt c p s t (limit c.a.q)) (empty : c.a.q.previous = 0) :
    ∃ u, Segment c.base c.caller t (stopEvents c) u ∧ ReportAt c p s u := by
  have ready := h.data.ready empty
  have l38 : Live c p s t 38 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have run := (stepBranch (j:=49) (k:=39) e l38 44 (.Regidx 5) (.Regidx 15)
    .BGEU (word (limit c.a.q)) (word (limit c.a.q)) rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans h.index))
    (reg15 _ _ ((prepare_read (by decide)).trans h.stop))).1
  rw [carry,if_pos (by simp)] at run
  obtain ⟨edge,live⟩ := l38.taken (j:=49) e run
  refine ⟨_,edge.recorded (data:=none) rfl (.done _),
    ⟨⟨⟨live.stable,h.frame,h.saved⟩,live.pc,?_⟩,?_,?_,?_,?_,ready⟩⟩
  all_goals simp (disch := decide) only [redirected,h.stack,h.peers,h.column,h.transfer,h.list]

end Libp2p.FanoutList.RISCV64
