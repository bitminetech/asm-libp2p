import Proofs.RpcSubX86_64Clear
import Proofs.RpcSubX86_64Announce

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem setSubscription (e : Boundary rights c s) (ix : Nat) (row : Row c.a ix)
    (h : At c s t (c.base+974)) (data : Payload c.a c.frame (view t.mem) f ix)
    (old : (view t.mem).read64 (c.a.sub ix) = member c.a.q ix) :
    ∃ u, Segment rights c.base t (refreshEventsAt c ix) u ∧ At c s u (c.base+1146) ∧
      (view u.mem) = (view t.mem).write64 (c.a.sub ix) (RpcSub.retained c.a.q f ix) := by
  obtain ⟨v,rv,hv,mv⟩ := setFlags e h data.cell row.editCell.read old data.options row.editCell
  obtain ⟨u,ru,hu,mu⟩ := updatedYes e hv
  exact ⟨u,rv.append ru,hu,by rw [mu,mv];rfl⟩

theorem countSubscriber (e : Boundary rights c s) (ix : Nat) (row : Row c.a ix)
    (lim : (topic c.a.q f).length ≤ 256)
    (h : At c s t (c.base+951)) (data : Payload c.a c.frame (view t.mem) f ix)
    (old : (view t.mem).read64 (c.a.sub ix) = member c.a.q ix)
    (before : (view t.mem).read64 (c.a.topic ix+312) = x) :
    ∃ u, Segment rights c.base t (addOneEvents c (c.a.topic ix) ++ refreshEventsAt c ix) u ∧ At c s u (c.base+1146) ∧
      (view u.mem) = ((view t.mem).write64 (c.a.topic ix+312) (x+1)).write64
        (c.a.sub ix) (RpcSub.retained c.a.q f ix) := by
  have ok := row.edit 312 (by decide)
  obtain ⟨v,rv,hv,mv⟩ := addOne e h data.row ok.read before ok
  have away : Except (view t.mem) (view v.mem) (covers (c.a.topic ix) 456) := by
    rw [mv]
    exact fun z hz => Except.store _ _ _ z (fun b => hz (covers.slice (i:=312) b (by decide)))
  have keep : Beyond c (view t.mem) (view v.mem) :=
    fun z hz => away z (fun r => hz (.inr (.inl (row.topic _ r))))
  obtain ⟨u,ru,hu,mu⟩ := setSubscription e ix row hv (data.keep lim (stay e keep 48 424 (by decide)))
    ((row.frame away).trans old)
  exact ⟨u,rv.append ru,hu,by rw [mu,mv]⟩

theorem classify (e : Boundary rights c s) {ix : Nat} (h : At c s t (c.base+789))
    (data : Payload c.a c.frame (view t.mem) f ix) :
    ∃ u, Segment rights c.base t (classifyEvents c) u ∧ (view u.mem) = (view t.mem) ∧
      if f.subscribe = 0 then At c s u (c.base+1006) else At c s u (c.base+804) := by
  obtain ⟨v,rv,hv,mv,r⟩ := readBit e h data.sub
  by_cases off : f.subscribe = 0
  · obtain ⟨u,ru,hu,mu⟩ := departureYes e hv r off
    exact ⟨u,rv.append ru,mu.trans mv,by rw [if_pos off];exact hu⟩
  obtain ⟨u,ru,hu,mu⟩ := departureNo e hv r off
  exact ⟨u,rv.append ru,mu.trans mv,by rw [if_neg off];exact hu⟩

theorem subscribe (e : Boundary rights c s) (ix : Nat) (hi : ix < c.a.q.entries.length)
    (b : Bounded c.a.q.bytes.length f) (pos : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+804)) (data : Payload c.a c.frame (view t.mem) f ix)
    (ready : Ready c.a (view s.mem) (view t.mem)) :
    ∃ u, Segment rights c.base t (joinEvents c f ix) u ∧ At c s u (c.base+1146) ∧
      (view u.mem) = join Arm64.Memory.write64 Arm64.Memory.write8 (c.a.sub ix) (c.a.topic ix)
        c.a.q f ix (view t.mem) := by
  have row := e.geometry.layout hi
  have small : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
  have state := Ready.node e.geometry ready
  have old := row.memberAt state (initialData e) hi
  obtain ⟨a,ra,ha,ma,arg⟩ := readIndex e h data.slot
  by_cases new : index c.a.q f = -1
  · obtain ⟨d,rd,hd,md⟩ := existingNo e ha arg new
    obtain ⟨k,rk,hk,mk⟩ := initTopic e ix row b pos lim hd (by rw [md,ma];exact data)
    rw [md,ma] at mk
    have info := installFacts (c.a.topic ix) c.a.q f (view t.mem) small
    dsimp only at info
    rw [← mk] at info
    have keep : Beyond c (view t.mem) (view k.mem) :=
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

end Libp2p.RpcSub.X86_64
