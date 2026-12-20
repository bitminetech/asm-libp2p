import Proofs.RpcMsgARM64Heap
import Proofs.RpcMsgDelivery

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


variable {j : Nat} {seed : Word}

theorem outsideStack (e : Boundary c s) (ok : c.a.writes x) : c.owned x ∧ ¬protectedByte c x := by
  refine ⟨.inr ok,?_⟩
  rintro (hx|hx)
  · exact e.stackApart _ (inFrame (hx.within (by decide))) (Args.writesData ok)
  · have eq : c.frame = c.frame-4096+word 4096 := by bv_omega
    have inside : covers c.frame 640 x := covers.slice (i:=624) hx (by decide)
    rw [eq] at inside
    exact e.stackApart _ (inside.slice (by decide)) (Args.writesData ok)

theorem retainDetails (e : Boundary c s) (fit : (topic c.a.q f).length ≤ 256)
    (d : Details c.a c.frame m f j seed) (changeOnly : Except m n c.a.writes) :
    Details c.a c.frame n f j seed := by
  have beyond : Beyond c m n := fun x no => changeOnly x (fun hx => no (.inr hx))
  have apart := e.geometry.separateInputs
  exact ⟨pendingSafe e fit d.pending beyond,(shield e beyond 472 ⟨472,by decide,by decide,by decide,rfl⟩ (by decide)).trans d.result,
    (changeOnly.region apart.1).whole.trans d.peer,(changeOnly.region apart.2).whole.trans d.now⟩

theorem detailsAfter (e : Boundary c s) (b : Bounded c.a.q.bytes.length f)
    (fit : (topic c.a.q f).length ≤ 256) (safe : Untouched c.a s.mem t.mem) (ready : Pending c.a c.frame t.mem f j seed)
    (mem : u.mem = heapView c.a c.frame f t.mem) :
    Details c.a c.frame u.mem f j seed ∧ AtBytes u.mem (bodySource c.a f) (payload c.a.q f) ∧
    Untouched c.a (afterHeap c.a f s.mem) u.mem := by
  rw [mem]
  have effect := heapEffect e.geometry b t.mem c.frame
  have kept := safe.trans ((workspace e).write _ 472 (by decide) (by decide) (by decide) (heapResult (messageHeap c.a.q f)))
  have d := initialData e
  refine ⟨?_,?_,heapPublic e.geometry (workspace e) b safe⟩
  · apply retainDetails e fit _ (fun x no => effect.1 x (fun hx => no (.inl hx)))
    exact ⟨ready.scratch _ fit,RandomBlock.store_load _ _ _,
      (kept.wordAt e.geometry.input).trans d.peer,(kept.wordAt e.geometry.clock).trans d.now⟩
  · apply sourceBytes b d
    exact ((kept.buffer (p:=c.a.state) (n:=c.a.extent) (by simp [Args.buffers])).part e.geometry.packet).trans effect.2

end Libp2p.RpcMsg.ARM64
