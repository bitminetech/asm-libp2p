import Proofs.ConnTeardownRISCV64Branch0
import Proofs.ConnTeardownRISCV64Streams
import Proofs.ConnTeardownRISCV64Peers
import Proofs.ConnTeardownRISCV64Row
import Proofs.ConnTeardownRISCV64Branch1
import Proofs.ConnTeardownRISCV64Parcel
import Models.ConnTeardownRISCV64Packet
import Proofs.ConnTeardownPack
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : StreamKill.Request}

theorem successorSlot (e : Boundary c p s) (h : At c p s t (c.base+232))
    (tr : Tracked c.a c.frame m (view p t) (primed c.a r))
    (j0 : t.regs.get? .x10 = some (c.a.state))
    (j3 : t.regs.get? .x13 = some (c.a.stream r))
    (j5 : t.regs.get? .x15 = some (word r.free.streams))
    (j7 : t.regs.get? .x17 = some (r.free.next)) :
    ∃ u, Segment c.base c.caller t (nextEvents c r) u ∧
    At c p s u (c.base+260) ∧ Tracked c.a c.frame m (view p u) (linked c.a r) ∧
    u.regs.get? .x10 = some (c.a.state) ∧
    u.regs.get? .x13 = some (c.a.stream r) := by
  by_cases last : r.free.next = -1
  · obtain ⟨u,run,hu,mu,u0,u3⟩ := lastLinkYes e h j7 last
    have eq : linked c.a r = primed c.a r := by
      simp [linked,primed,StreamFree.right,last,word]
    rw [nextEvents,if_pos last,eq]
    exact ⟨u,run,hu,Tracked.move tr mu,u0.trans j0,u3.trans j3⟩
  obtain ⟨a,ra,ha,ma,a0,a3,a5,a7⟩ := lastLinkNo e h j7 last
  obtain ⟨u,run,hu,mu,u0,u3⟩ := following (r:=r) e ha (a0.trans j0) (a3.trans j3) (a5.trans j5) (a7.trans j7)
  have right : r.free.next * 368#64 + word r.free.streams + 120 = word (StreamFree.right r.free) :=
    (congrArg (fun z => z + 120#64) (BitVec.add_comm _ _)).trans (successor r last)
  rw [right] at mu
  have seen := Tracked.move (remember e (Tracked.move tr ma) 112 (word (StreamFree.right r.free)) (by decide) (by decide) (by decide)) mu
  have eq : updateWord (primed c.a r) 112 (word (StreamFree.right r.free)) = linked c.a r := by
    funext j
    simp only [primed,linked,updateWord]
    split <;> rfl
  rw [eq] at seen
  rw [nextEvents,if_neg last]
  exact ⟨u,ra.append run,hu,seen,u0,u3⟩

theorem collectRow (e : Boundary c p s) (member : Member c.a.q r)
    (kind : r.kind - 1 < 2) (peer : r.free.peer ≠ -1)
    (data : ∀ n, Untouched c.a m n → StreamData c.a r n.read64)
    (h : At c p s t (c.base+296)) (tr : Tracked c.a c.frame m (view p t) (updateWord (linked c.a r) 120 0))

    (j0 : t.regs.get? .x10 = some (c.a.state))
    (j6 : t.regs.get? .x16 = some (r.free.peer)) :
    ∃ u, Segment c.base c.caller t (rowEvents c r) u ∧
    At c p s u (c.base+344) ∧ Tracked c.a c.frame m (view p u) (envelope c.a r) ∧
    u.regs.get? .x10 = some (c.a.state) := by
  have present := member.rowPresent kind peer
  obtain ⟨a,ra,ha,ma,a0,a6⟩ := peerOffsetOf (r:=r) e h j0 j6 (data _ tr.1).peers
  have row := a6.trans (congrArg some ((BitVec.add_comm _ _).trans (member.peerOffset kind peer)))
  obtain ⟨b,rb,hb,mb,b0,b6⟩ := rowPointer (r:=r) e ha a0 row
  have tb := Tracked.move (remember e (Tracked.move tr ma) 120 (word (StreamFree.gossip r.free)) (by decide) (by decide) (by decide)) mb
  have eq : updateWord (updateWord (linked c.a r) 120 0) 120 (word (StreamFree.gossip r.free)) =
      rooted c.a r := by
    funext j
    simp only [rooted,updateWord]
    split <;> rfl
  rw [eq] at tb
  have base := b6.trans (congrArg some (BitVec.add_comm _ _))
  obtain ⟨d,rd,hd,md,d0,d6⟩ := outgoing e member present hb b0 base
    ((data _ tb.1).outbound present) ((data _ tb.1).inbound present)
  have td := Tracked.move (remember e (remember e tb 200 (r.free.outbound) (by decide) (by decide) (by decide)) 208 (r.free.inbound) (by decide) (by decide) (by decide)) md
  obtain ⟨u,ru,hu,mu,u0⟩ := ready e member present hd d0 d6 ((data _ td.1).rowFlags present)
  rw [envelope,if_neg present]
  exact ⟨u,(ra.append (rb.append (rd.append ru))),hu,Tracked.move (remember e td 216 (r.free.flags) (by decide) (by decide) (by decide)) mu,u0⟩


end Libp2p.ConnTeardown.RISCV64
