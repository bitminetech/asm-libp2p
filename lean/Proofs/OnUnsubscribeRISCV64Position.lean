import Proofs.OnUnsubscribeDepartures
import Models.OnUnsubscribeRISCV64Environment
import Proofs.OnUnsubscribeRISCV64Limits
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
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem nextRow (c : Call) (p : Mapping) (s : Machine) (i j : Nat) :
    beforeRow c p s i (j+1) =
      if joined (c.a.q.row j) then
        leaveState c p i j (c.a.q.row j).leave (afterPrune c p s i j)
      else beforeRow c p s i j := by
  unfold beforeRow afterPrune priorRows
  rw [departures_succ]
  simp only [Nat.zero_add]
  rfl

structure Position (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) (pc : Word) : Prop extends At c p s t pc where
  rack : Ready c (view p t) i
  cell : t.regs.get? .x10 = some (c.a.cell i j)
  index : t.regs.get? .x13 = some (word j)
  remaining : t.regs.get? .x15 = some (word (c.a.q.peers - j))

structure Visiting (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) : Prop extends
    Position c p s t i j (c.base+224) where
  prior : beforeRow c p s i j (project c.a (view p t))

structure Skipping (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) : Prop extends
    Position c p s t i j (c.base+344) where
  prior : beforeRow c p s i (j+1) (project c.a (view p t))

structure Joined (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) : Prop extends
    Position c p s t i j (c.base+240) where
  prior : beforeRow c p s i j (project c.a (view p t))

structure Finished (c : Call) (p : Mapping) (s t : Machine) (i : Nat) : Prop extends
    At c p s t (c.base+364) where
  rack : Ready c (view p t) i
  prior : afterPeers c p s i (project c.a (view p t))

theorem prepare (e : Boundary c p s) (h : Selected c p s t i) (yes : active c.a.q i) :
    ∃ u, Segment c.base c.caller t (prepareEvents c i) u ∧ Visiting c p s u i 0 := by
  obtain ⟨v,first,v0⟩ := mark e h yes
  obtain ⟨w,second,w0⟩ := fill1 e v0
  obtain ⟨x,third,x0⟩ := fill2 e w0
  obtain ⟨u,last,out⟩ := fill3 e x0
  rw [setupEvents]
  refine ⟨u,((first.append second).append third).append last,⟨⟨out.toAt,out.rack,
    out.cell,out.index,out.remaining⟩,out.prior⟩⟩

end Libp2p.OnUnsubscribe.RISCV64
