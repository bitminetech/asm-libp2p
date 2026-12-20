import Proofs.RpcSubRISCV64Clear
import Proofs.RpcSubRISCV64Announce
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem setSubscription (e : Boundary c p s) (ix : Nat) (row : Row c.a ix)
    (h : At c p s t (c.base+728)) (data : Payload c.a c.frame (view p t) f ix)
    (old : (view p t).read64 (c.a.sub ix) = member c.a.q ix) :
    ∃ u, Segment c.base c.caller t (refreshEventsAt c ix) u ∧ At c p s u (c.base+924) ∧
      (view p u) = (view p t).write64 (c.a.sub ix) (RpcSub.retained c.a.q f ix) := by
  obtain ⟨v,rv,hv,mv⟩ := setFlags e h data.cell row.editCell.read old data.options row.editCell
  obtain ⟨u,ru,hu,mu⟩ := updatedYes e hv
  exact ⟨u,rv.append ru,hu,by rw [mu,mv];rfl⟩

theorem countSubscriber (e : Boundary c p s) (ix : Nat) (row : Row c.a ix)
    (lim : (topic c.a.q f).length ≤ 256)
    (h : At c p s t (c.base+712)) (data : Payload c.a c.frame (view p t) f ix)
    (old : (view p t).read64 (c.a.sub ix) = member c.a.q ix)
    (before : (view p t).read64 (c.a.topic ix+312) = x) :
    ∃ u, Segment c.base c.caller t (addOneEvents c (c.a.topic ix) ++ refreshEventsAt c ix) u ∧ At c p s u (c.base+924) ∧
      (view p u) = ((view p t).write64 (c.a.topic ix+312) (x+1)).write64
        (c.a.sub ix) (RpcSub.retained c.a.q f ix) := by
  have ok := row.edit 312 (by decide)
  obtain ⟨v,rv,hv,mv⟩ := addOne e h data.row ok.read before ok
  have away : Except (view p t) (view p v) (covers (c.a.topic ix) 456) := by
    rw [mv]
    exact fun z hz => Except.store _ _ _ z (fun b => hz (covers.slice (i:=312) b (by decide)))
  have keep : Beyond c (view p t) (view p v) :=
    fun z hz => away z (fun r => hz (.inr (.inl (row.topic _ r))))
  obtain ⟨u,ru,hu,mu⟩ := setSubscription e ix row hv (data.keep lim (stay e keep 48 424 (by decide)))
    ((row.frame away).trans old)
  exact ⟨u,rv.append ru,hu,by rw [mu,mv]⟩

theorem classify (e : Boundary c p s) {ix : Nat} (h : At c p s t (c.base+588))
    (data : Payload c.a c.frame (view p t) f ix) :
    ∃ u, Segment c.base c.caller t (classifyEvents c) u ∧ (view p u) = (view p t) ∧
      if f.subscribe = 0 then At c p s u (c.base+760) else At c p s u (c.base+596) := by
  obtain ⟨v,rv,hv,mv,r⟩ := readBit e h data.sub
  by_cases off : f.subscribe = 0
  · obtain ⟨u,ru,hu,mu⟩ := departureYes e hv r off
    exact ⟨u,rv.append ru,mu.trans mv,by rw [if_pos off];exact hu⟩
  obtain ⟨u,ru,hu,mu⟩ := departureNo e hv r off
  exact ⟨u,rv.append ru,mu.trans mv,by rw [if_neg off];exact hu⟩

theorem subscribe (e : Boundary c p s) (ix : Nat) (hi : ix < c.a.q.entries.length)
    (b : Bounded c.a.q.bytes.length f) (pos : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c p s t (c.base+596)) (data : Payload c.a c.frame (view p t) f ix)
    (ready : Ready c.a (view p s) (view p t)) :
    ∃ u, Segment c.base c.caller t (joinEvents c f ix) u ∧ At c p s u (c.base+924) ∧
      (view p u) = join Arm64.Memory.write64 Arm64.Memory.write8 (c.a.sub ix) (c.a.topic ix)
        c.a.q f ix (view p t) := by
  have row := e.geometry.layout hi
  have small : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
  have state := Ready.node e.geometry ready
  have old := row.memberAt state (initialData e) hi
  obtain ⟨a,ra,ha,ma,arg⟩ := readIndex e h data.slot
  by_cases new : index c.a.q f = -1
  · obtain ⟨d,rd,hd,md⟩ := existingNo e ha arg new
    obtain ⟨k,rk,hk,mk⟩ := initTopic e ix row b pos lim hd (by rw [md,ma];exact data)
    rw [md,ma] at mk
    have info := installFacts (c.a.topic ix) c.a.q f (view p t) small
    dsimp only at info
    rw [← mk] at info
    have keep : Beyond c (view p t) (view p k) :=
      fun z hz => info.1 z (fun r => hz (.inr (.inl (row.topic _ r))))
    obtain ⟨u,ru,hu,mu⟩ := countSubscriber e ix row small hk
      (data.keep small (stay e keep 48 424 (by decide))) ((row.frame info.1).trans old) info.2
    refine ⟨u,?_,hu,?_⟩
    · simpa only [joinEvents,if_pos new,List.append_assoc] using ((ra.append rd).append rk).append ru
    · rw [mu,mk,join,if_pos new]
  obtain ⟨d,rd,hd,md⟩ := existingYes e ha arg new
  have before := (row.read state 312 (by decide)).trans ((initialData e).subscribers _ hi)
  rw [← ma,← md] at data old before
  obtain ⟨u,ru,hu,mu⟩ := countSubscriber e ix row small hd data old before
  refine ⟨u,?_,hu,?_⟩
  · simpa only [joinEvents,if_neg new,List.append_nil,List.append_assoc] using (ra.append rd).append ru
  · rw [mu,md,ma,join,if_neg new]

end Libp2p.RpcSub.RISCV64
