import Proofs.RpcPartialX86_64Space
import Proofs.RpcPartialX86_64Emit
import Proofs.RpcPartialX86_64Branch5
import Proofs.RpcPartialX86_64Outcome
import Models.RpcPartialX86_64Output
import Proofs.RpcPartialRecord

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem keepPayload (e : Boundary rights c s) (data : Payload c.a.q c.frame m f)
    (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (edit : c.a.editWord x) (v : Word) :
    Payload c.a.q c.frame (m.write64 x v) f := by
  apply data.keep lim b
  apply keepStore
  intro y hy raw
  exact e.stackApart _ (inFrame (raw.within (by decide))) (Args.writesData (edit _ hy))

theorem fixed (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c s t (c.base+830)) (data : Payload c.a.q c.frame (view t.mem) f) (dest : (view t.mem).read64 (c.frame+488) = c.a.dest) :
    ∃ u, Segment rights c.base t (fixedEvents c) u ∧ At c s u (c.base+898) ∧ Payload c.a.q c.frame (view u.mem) f ∧
      (view u.mem) = headWords c.a f (view t.mem) ∧ u.regs.r8 = c.a.dest ∧
      u.regs.r10 = word f.metadata.size := by
  obtain ⟨v,rv,hv,mv,v4⟩ := firstWords e h dest data.peer (editAt e.geometry ok 16 (by decide)) data.flagsAt (editAt e.geometry ok 24 (by decide)) data.size (editAt e.geometry ok 32 (by decide))
  have dv : Payload c.a.q c.frame (view v.mem) f := by rw [mv];exact (keepPayload e (keepPayload e (keepPayload e data b lim (editAt e.geometry ok 16 (by decide)) _) b lim (editAt e.geometry ok 24 (by decide)) _) b lim (editAt e.geometry ok 32 (by decide)) _)
  obtain ⟨u,ru,hu,mu,u4,u6⟩ := groupWords e hv v4 dv.group (editAt e.geometry ok 40 (by decide)) dv.glen (editAt e.geometry ok 48 (by decide)) dv.xlen (editAt e.geometry ok 64 (by decide))
  refine ⟨u,rv.append ru,hu,?_,?_,u4,u6⟩
  · rw [mu];exact (keepPayload e (keepPayload e (keepPayload e dv b lim (editAt e.geometry ok 40 (by decide)) _) b lim (editAt e.geometry ok 48 (by decide)) _) b lim (editAt e.geometry ok 64 (by decide)) _)
  · rw [mu,mv];rfl


theorem putMeta (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c s t (c.base+898)) (data : Payload c.a.q c.frame (view t.mem) f) (dest : t.regs.r8 = c.a.dest)
    (len : t.regs.r10 = word f.metadata.size) :
    ∃ u, Segment rights c.base t (putMetaEvents c f) u ∧ At c s u (c.base+913) ∧ Payload c.a.q c.frame (view u.mem) f ∧
      (view u.mem) = metaWord c.a f (view t.mem) ∧ u.regs.r8 = c.a.dest := by
  have eq := (sizeWord e.geometry b).1
  have trace : putMetaEvents c f = emptyMetadataEvents c ++
      (if f.metadata.size = 0 then [] else metadataOffsetEvents c) := rfl
  have out : metaWord c.a f (view t.mem) =
      if f.metadata.size = 0 then (view t.mem) else
        (view t.mem).write64 (c.a.dest+56) (word (c.a.q.offset+f.metadata.start)) := rfl
  by_cases empty : f.metadata.size = 0
  · obtain ⟨u,ru,hu,mu,u4⟩ := emptyMetadataYes e h len (eq.mpr empty)
    exact ⟨u,by rw [trace,if_pos empty,List.append_nil];exact ru,hu,
      by rw [mu];exact data,by rw [out,if_pos empty,mu],u4.trans dest⟩
  obtain ⟨v,rv,hv,mv,v4⟩ := emptyMetadataNo e h len (fun he => empty (eq.mp he))
  have dv : Payload c.a.q c.frame (view v.mem) f := by rw [mv];exact data
  obtain ⟨u,ru,hu,mu,u4,_⟩ := metadataOffset e hv (v4.trans dest) (dv.metaOffset empty) (editAt e.geometry ok 56 (by decide))
  exact ⟨u,by rw [trace,if_neg empty];exact rv.append ru,hu,
    by rw [mu];exact (keepPayload e dv b lim (editAt e.geometry ok 56 (by decide)) _),by rw [out,if_neg empty,mu,mv],u4⟩


theorem putMessage (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c s t (c.base+922)) (data : Payload c.a.q c.frame (view t.mem) f) (dest : t.regs.r8 = c.a.dest)
    (len : t.regs.r10 = word (selectedMsg c.a.q f).size) :
    ∃ u, Segment rights c.base t (putMessageEvents c f) u ∧ At c s u (c.base+937) ∧ Payload c.a.q c.frame (view u.mem) f ∧
      (view u.mem) = msgWord c.a f (view t.mem) ∧ u.regs.r8 = c.a.dest := by
  have eq := (sizeWord e.geometry b).2
  have trace : putMessageEvents c f = emptyMessageEvents c ++
      (if (selectedMsg c.a.q f).size = 0 then [] else messageOffsetEvents c) := rfl
  have out : msgWord c.a f (view t.mem) =
      if (selectedMsg c.a.q f).size = 0 then (view t.mem) else
        (view t.mem).write64 (c.a.dest+72) (word (c.a.q.offset+(selectedMsg c.a.q f).start)) := rfl
  by_cases empty : (selectedMsg c.a.q f).size = 0
  · obtain ⟨u,ru,hu,mu,u4⟩ := emptyMessageYes e h len (eq.mpr empty)
    exact ⟨u,by rw [trace,if_pos empty,List.append_nil];exact ru,hu,
      by rw [mu];exact data,by rw [out,if_pos empty,mu],u4.trans dest⟩
  obtain ⟨v,rv,hv,mv,v4⟩ := emptyMessageNo e h len (fun he => empty (eq.mp he))
  have dv : Payload c.a.q c.frame (view v.mem) f := by rw [mv];exact data
  obtain ⟨u,ru,hu,mu,u4,_⟩ := messageOffset e hv (v4.trans dest) (dv.msg empty) (editAt e.geometry ok 72 (by decide))
  exact ⟨u,by rw [trace,if_neg empty];exact rv.append ru,hu,
    by rw [mu];exact (keepPayload e dv b lim (editAt e.geometry ok 72 (by decide)) _),by rw [out,if_neg empty,mu,mv],u4⟩


theorem writeFields (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c s t (c.base+830)) (data : Payload c.a.q c.frame (view t.mem) f) (dest : (view t.mem).read64 (c.frame+488) = c.a.dest) :
    ∃ u, Segment rights c.base t (storeEvents c f) u ∧ At c s u (c.base+937) ∧ Payload c.a.q c.frame (view u.mem) f ∧
      (view u.mem) = msgWord c.a f ((metaWord c.a f (headWords c.a f (view t.mem))).write64
        (c.a.dest+80) (word (selectedMsg c.a.q f).size)) ∧ u.regs.r8 = c.a.dest := by
  obtain ⟨v,rv,hv,dv,mv,v4,v6⟩ := fixed e b lim ok h data dest
  obtain ⟨w,rw0,hw,dw,mw,w4⟩ := putMeta e b lim ok hv dv v4 v6
  obtain ⟨y,ry,hy,my,y4,y6⟩ := messageSize e hw w4 dw.mlen (editAt e.geometry ok 80 (by decide))
  have dy : Payload c.a.q c.frame (view y.mem) f := by rw [my];exact (keepPayload e dw b lim (editAt e.geometry ok 80 (by decide)) _)
  obtain ⟨u,ru,hu,du,mu,u4⟩ := putMessage e b lim ok hy dy y4 y6
  exact ⟨u,((rv.append rw0).append ry).append ru,hu,du,by rw [mu,my,mw,mv],u4⟩

end Libp2p.RpcPartial.X86_64
