import Proofs.OnUnsubscribeDepartures
import Models.OnUnsubscribeARM64Environment
import Proofs.OnUnsubscribeARM64Limits

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem nextRow (c : Call) (s : State) (i j : Nat) :
    beforeRow c s i (j+1) =
      if joined (c.a.q.row j) then
        leaveState c i j (c.a.q.row j).leave (afterPrune c s i j)
      else beforeRow c s i j := by
  unfold beforeRow afterPrune priorRows
  rw [departures_succ]
  simp only [Nat.zero_add]
  rfl

structure Position (c : Call) (s t : State) (i j : Nat) (pc : Word) : Prop extends At c s t pc where
  rack : Ready c t.mem i
  cell : t.readReg64 .x0 = c.a.cell i j
  index : t.readReg64 .x3 = word j
  remaining : t.readReg64 .x5 = word (c.a.q.peers - j)

structure Visiting (c : Call) (s t : State) (i j : Nat) : Prop extends
    Position c s t i j (c.base+232) where
  prior : beforeRow c s i j (project c.a t.mem)

structure Skipping (c : Call) (s t : State) (i j : Nat) : Prop extends
    Position c s t i j (c.base+308) where
  prior : beforeRow c s i (j+1) (project c.a t.mem)

structure Joined (c : Call) (s t : State) (i j : Nat) : Prop extends
    Position c s t i j (c.base+248) where
  prior : beforeRow c s i j (project c.a t.mem)

structure Finished (c : Call) (s t : State) (i : Nat) : Prop extends
    At c s t (c.base+328) where
  rack : Ready c t.mem i
  prior : afterPeers c s i (project c.a t.mem)

theorem prepare (e : Boundary c s) (h : Selected c s t i) (yes : active c.a.q i) :
    ∃ u, Segment c.base t (prepareEvents c i) u ∧ Visiting c s u i 0 := by
  obtain ⟨v,first,v0⟩ := mark e h yes
  obtain ⟨w,second,w0⟩ := fill1 e v0
  obtain ⟨x,third,x0⟩ := fill2 e w0
  obtain ⟨u,last,out⟩ := fill3 e x0
  rw [setupEvents]
  refine ⟨u,((first.append second).append third).append last,⟨⟨out.toAt,out.rack,
    out.cell,out.index,out.remaining⟩,out.prior⟩⟩

end Libp2p.OnUnsubscribe.ARM64
