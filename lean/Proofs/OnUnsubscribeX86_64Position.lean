import Proofs.OnUnsubscribeDepartures
import Models.OnUnsubscribeX86_64Environment
import Proofs.OnUnsubscribeX86_64Limits

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {i j : Nat}

theorem nextRow (c : Call) (s : Cpu) (i j : Nat) :
    beforeRow c s i (j+1) =
      if joined (c.a.q.row j) then
        leaveState c i j (c.a.q.row j).leave (afterPrune c s i j)
      else beforeRow c s i j := by
  unfold beforeRow afterPrune priorRows
  rw [departures_succ]
  simp only [Nat.zero_add]
  rfl

structure Position (c : Call) (s t : Cpu) (i j : Nat) (pc : Word) : Prop extends At c s t pc where
  rack : Ready c (view t.mem) i
  cell : t.regs.rdi = c.a.cell i j
  index : t.regs.rcx = word j
  remaining : t.regs.r9 = word (c.a.q.peers - j)

structure Visiting (c : Call) (s t : Cpu) (i j : Nat) : Prop extends
    Position c s t i j (c.base+247) where
  prior : beforeRow c s i j (project c.a (view t.mem))

structure Skipping (c : Call) (s t : Cpu) (i j : Nat) : Prop extends
    Position c s t i j (c.base+338) where
  prior : beforeRow c s i (j+1) (project c.a (view t.mem))

structure Joined (c : Call) (s t : Cpu) (i j : Nat) : Prop extends
    Position c s t i j (c.base+261) where
  prior : beforeRow c s i j (project c.a (view t.mem))

structure Finished (c : Call) (s t : Cpu) (i : Nat) : Prop extends
    At c s t (c.base+353) where
  rack : Ready c (view t.mem) i
  prior : afterPeers c s i (project c.a (view t.mem))

theorem prepare (e : Boundary rights c s) (h : Selected c s t i) (yes : active c.a.q i) :
    ∃ u, Segment rights c.base t (prepareEvents c i) u ∧ Visiting c s u i 0 := by
  obtain ⟨v,first,v0⟩ := mark e h yes
  obtain ⟨w,second,w0⟩ := fill1 e v0
  obtain ⟨x,third,x0⟩ := fill2 e w0
  obtain ⟨u,last,out⟩ := fill3 e x0
  rw [setupEvents]
  refine ⟨u,((first.append second).append third).append last,⟨⟨out.toAt,out.rack,
    out.cell,out.index,out.remaining⟩,out.prior⟩⟩

end Libp2p.OnUnsubscribe.X86_64
