import Proofs.RpcPartialRISCV64Space
import Proofs.RpcPartialRISCV64Emit
import Proofs.RpcPartialRISCV64Branch5
import Proofs.RpcPartialRISCV64Outcome
import Models.RpcPartialRISCV64Output
import Proofs.RpcPartialRecord
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem keepPayload (e : Boundary c p s) (data : Payload c.a.q c.frame m f)
    (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (edit : c.a.editWord x) (v : Word) :
    Payload c.a.q c.frame (m.write64 x v) f := by
  apply data.keep lim b
  apply keepStore
  intro y hy raw
  exact e.stackApart _ (inFrame (raw.within (by decide))) (Args.writesData (edit _ hy))

theorem fixed (e : Boundary c p s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c p s t (c.base+620)) (data : Payload c.a.q c.frame (view p t) f) (dest : (view p t).read64 (c.frame+488) = c.a.dest) :
    ∃ u, Segment c.base c.caller t (fixedEvents c) u ∧ At c p s u (c.base+672) ∧ Payload c.a.q c.frame (view p u) f ∧
      (view p u) = headWords c.a f (view p t) ∧ u.regs.get? .x14 = some (c.a.dest) ∧
      u.regs.get? .x16 = some (word f.metadata.size) := by
  obtain ⟨v,rv,hv,mv,v4⟩ := firstWords e h dest data.peer (editAt e.geometry ok 16 (by decide)) data.flagsAt (editAt e.geometry ok 24 (by decide)) data.size (editAt e.geometry ok 32 (by decide))
  have dv : Payload c.a.q c.frame (view p v) f := by rw [mv];exact (keepPayload e (keepPayload e (keepPayload e data b lim (editAt e.geometry ok 16 (by decide)) _) b lim (editAt e.geometry ok 24 (by decide)) _) b lim (editAt e.geometry ok 32 (by decide)) _)
  obtain ⟨u,ru,hu,mu,u4,u6⟩ := groupWords e hv v4 dv.group (editAt e.geometry ok 40 (by decide)) dv.glen (editAt e.geometry ok 48 (by decide)) dv.xlen (editAt e.geometry ok 64 (by decide))
  refine ⟨u,rv.append ru,hu,?_,?_,u4,u6⟩
  · rw [mu];exact (keepPayload e (keepPayload e (keepPayload e dv b lim (editAt e.geometry ok 40 (by decide)) _) b lim (editAt e.geometry ok 48 (by decide)) _) b lim (editAt e.geometry ok 64 (by decide)) _)
  · rw [mu,mv];rfl


theorem putMeta (e : Boundary c p s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c p s t (c.base+672)) (data : Payload c.a.q c.frame (view p t) f) (dest : t.regs.get? .x14 = some (c.a.dest))
    (len : t.regs.get? .x16 = some (word f.metadata.size)) :
    ∃ u, Segment c.base c.caller t (putMetaEvents c f) u ∧ At c p s u (c.base+684) ∧ Payload c.a.q c.frame (view p u) f ∧
      (view p u) = metaWord c.a f (view p t) ∧ u.regs.get? .x14 = some (c.a.dest) := by
  have eq := (sizeWord e.geometry b).1
  have trace : putMetaEvents c f = emptyMetadataEvents c ++
      (if f.metadata.size = 0 then [] else metadataOffsetEvents c) := rfl
  have out : metaWord c.a f (view p t) =
      if f.metadata.size = 0 then (view p t) else
        (view p t).write64 (c.a.dest+56) (word (c.a.q.offset+f.metadata.start)) := rfl
  by_cases empty : f.metadata.size = 0
  · obtain ⟨u,ru,hu,mu,u4⟩ := emptyMetadataYes e h len (eq.mpr empty)
    exact ⟨u,by rw [trace,if_pos empty,List.append_nil];exact ru,hu,
      by rw [mu];exact data,by rw [out,if_pos empty,mu],u4.trans dest⟩
  obtain ⟨v,rv,hv,mv,v4⟩ := emptyMetadataNo e h len (fun he => empty (eq.mp he))
  have dv : Payload c.a.q c.frame (view p v) f := by rw [mv];exact data
  obtain ⟨u,ru,hu,mu,u4,_⟩ := metadataOffset e hv (v4.trans dest) (dv.metaOffset empty) (editAt e.geometry ok 56 (by decide))
  exact ⟨u,by rw [trace,if_neg empty];exact rv.append ru,hu,
    by rw [mu];exact (keepPayload e dv b lim (editAt e.geometry ok 56 (by decide)) _),by rw [out,if_neg empty,mu,mv],u4⟩


theorem putMessage (e : Boundary c p s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c p s t (c.base+692)) (data : Payload c.a.q c.frame (view p t) f) (dest : t.regs.get? .x14 = some (c.a.dest))
    (len : t.regs.get? .x16 = some (word (selectedMsg c.a.q f).size)) :
    ∃ u, Segment c.base c.caller t (putMessageEvents c f) u ∧ At c p s u (c.base+704) ∧ Payload c.a.q c.frame (view p u) f ∧
      (view p u) = msgWord c.a f (view p t) ∧ u.regs.get? .x14 = some (c.a.dest) := by
  have eq := (sizeWord e.geometry b).2
  have trace : putMessageEvents c f = emptyMessageEvents c ++
      (if (selectedMsg c.a.q f).size = 0 then [] else messageOffsetEvents c) := rfl
  have out : msgWord c.a f (view p t) =
      if (selectedMsg c.a.q f).size = 0 then (view p t) else
        (view p t).write64 (c.a.dest+72) (word (c.a.q.offset+(selectedMsg c.a.q f).start)) := rfl
  by_cases empty : (selectedMsg c.a.q f).size = 0
  · obtain ⟨u,ru,hu,mu,u4⟩ := emptyMessageYes e h len (eq.mpr empty)
    exact ⟨u,by rw [trace,if_pos empty,List.append_nil];exact ru,hu,
      by rw [mu];exact data,by rw [out,if_pos empty,mu],u4.trans dest⟩
  obtain ⟨v,rv,hv,mv,v4⟩ := emptyMessageNo e h len (fun he => empty (eq.mp he))
  have dv : Payload c.a.q c.frame (view p v) f := by rw [mv];exact data
  obtain ⟨u,ru,hu,mu,u4,_⟩ := messageOffset e hv (v4.trans dest) (dv.msg empty) (editAt e.geometry ok 72 (by decide))
  exact ⟨u,by rw [trace,if_neg empty];exact rv.append ru,hu,
    by rw [mu];exact (keepPayload e dv b lim (editAt e.geometry ok 72 (by decide)) _),by rw [out,if_neg empty,mu,mv],u4⟩


theorem writeFields (e : Boundary c p s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c p s t (c.base+620)) (data : Payload c.a.q c.frame (view p t) f) (dest : (view p t).read64 (c.frame+488) = c.a.dest) :
    ∃ u, Segment c.base c.caller t (storeEvents c f) u ∧ At c p s u (c.base+704) ∧ Payload c.a.q c.frame (view p u) f ∧
      (view p u) = msgWord c.a f ((metaWord c.a f (headWords c.a f (view p t))).write64
        (c.a.dest+80) (word (selectedMsg c.a.q f).size)) ∧ u.regs.get? .x14 = some (c.a.dest) := by
  obtain ⟨v,rv,hv,dv,mv,v4,v6⟩ := fixed e b lim ok h data dest
  obtain ⟨w,rw0,hw,dw,mw,w4⟩ := putMeta e b lim ok hv dv v4 v6
  obtain ⟨y,ry,hy,my,y4,y6⟩ := messageSize e hw w4 dw.mlen (editAt e.geometry ok 80 (by decide))
  have dy : Payload c.a.q c.frame (view p y) f := by rw [my];exact (keepPayload e dw b lim (editAt e.geometry ok 80 (by decide)) _)
  obtain ⟨u,ru,hu,du,mu,u4⟩ := putMessage e b lim ok hy dy y4 y6
  exact ⟨u,((rv.append rw0).append ry).append ru,hu,du,by rw [mu,my,mw,mv],u4⟩

end Libp2p.RpcPartial.RISCV64
