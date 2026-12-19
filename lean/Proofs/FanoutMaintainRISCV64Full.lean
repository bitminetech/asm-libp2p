import Proofs.FanoutMaintainRISCV64Keep
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
structure FullAt (c : Call) (p : Mapping) (s t : Machine) : Prop extends At c p s t (c.base+228) (goal c.a.q) where
  peers : t.regs.get? .x10 = some c.a.peers
  column : t.regs.get? .x11 = some c.a.column
  transfer : t.regs.get? .x12 = some c.a.transfer
  list : t.regs.get? .x13 = some c.a.list
  stop : t.regs.get? .x15 = some (word ((retained c.a.q).length))
  data : Before c.a (view p t)

def keepWalkEvents (c : Call) (n : Nat) := (List.range n).flatMap (keepEvents c)

theorem walkKept (e : Boundary c p s) (h : KeepAt c p s t 0) (n : Nat) (hn : n ≤ (retained c.a.q).length) :
    ∃ u, Segment c.base c.caller t (keepWalkEvents c n) u ∧ KeepAt c p s u n := by
  induction n with
  | zero => exact ⟨t,.done _,h⟩
  | succ n ih =>
    obtain ⟨u,ran,arrive⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨v,step,next⟩ := visitKept e arrive hn
    refine ⟨v,?_,next⟩
    simpa [keepWalkEvents,List.range_succ] using ran.append step

theorem stopKept (e : Boundary c p s) (h : KeepAt c p s t ((retained c.a.q).length)) :
    ∃ u, Segment c.base c.caller t (keptEvents c) u ∧ FullAt c p s u := by
  have ready := h.data.finish
  have l46 : Live c p s t 46 := ⟨h.stable,loaded e h.frame,h.ipAt⟩
  have run := (stepBranch (j:=57) (k:=47) e l46 44 (.Regidx 5) (.Regidx 15)
    .BGEU (word ((retained c.a.q).length)) (word ((retained c.a.q).length)) rfl rfl rfl
    (reg5 _ _ ((prepare_read (by decide)).trans h.index))
    (reg15 _ _ ((prepare_read (by decide)).trans h.stop))).1
  rw [carry,if_pos (by simp)] at run
  obtain ⟨edge,live⟩ := l46.taken (j:=57) e run
  refine ⟨_,edge.recorded (data:=none) rfl (.done _),
    ⟨⟨⟨live.stable,h.frame,h.saved⟩,live.pc,?_⟩,?_,?_,?_,?_,?_,ready⟩⟩
  all_goals simp (disch := decide) only [redirected,h.stack,h.peers,h.column,h.transfer,h.list,h.stop]

end Libp2p.FanoutMaintain.RISCV64
