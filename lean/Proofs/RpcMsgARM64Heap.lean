import Proofs.RpcMsgARM64Reserve
import Models.RpcMsgARM64Allocator
import Proofs.HeapAllocARM64Equal
import Proofs.RpcMsgHeapMemory

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


private theorem editsFrame (e : Boundary c s) (xs : List HeapAlloc.Edit) (valid : Metadata c.a xs)
    (mem : Memory) (ok : Same c s mem) :
    Same c s (HeapAlloc.applyEdits poke c.a.state (c.frame+472) mem xs) := by
  induction xs generalizing mem with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨j,z,b,_⟩ := valid x (by simp)
    have w : c.a.editWord (c.a.state+word j) := fun _ hx => .inl (hx.slice b)
    rw [HeapAlloc.applyEdits,List.foldl_cons,z]
    exact ih valid.rest _ (Same.writeAt e ok (.inr w) _)

private theorem editsView  (xs : List HeapAlloc.Edit) (mem : Memory) :
    view (HeapAlloc.applyEdits poke c.a.state (c.frame+472) mem xs) =
      HeapAlloc.applyEdits Arm64.Memory.write64 c.a.state (c.frame+472) (view mem) xs := by
  induction xs generalizing mem with
  | nil => rfl
  | cons x xs ih =>
    simp only [HeapAlloc.applyEdits,List.foldl_cons]
    unfold HeapAlloc.applyEdits at ih
    rw [ih,writeView ]

theorem allocateCall (e : Boundary c s) (env : AllocEnvironment c s) {j : Nat} {seed : Word}
    (h : Held c s t) (site : AllocSite c t) (b : Bounded c.a.q.bytes.length f)
    (safe : Untouched c.a s.mem t.mem) (ready : Pending c.a c.frame t.mem f j seed) :
    ∃ u, AllocRun c f t u ∧ At c s u (c.base+692) ∧
      u.mem = heapView c.a c.frame f t.mem := by
  have entry := env f (messageValid e.geometry b) t h.frame h.live site
    (heapInputs e.geometry (initialData e) safe ready)
  obtain ⟨tail,plan,ok,_⟩ := heapPlan e.geometry b

  obtain ⟨u,run,abi,_,post,_⟩ := HeapAlloc.ARM64.verified entry
  have raw : u.mem = HeapAlloc.expected poke c.a.state (c.frame+472) (messageHeap c.a.q f) t.mem := by
    rw [post,HeapAlloc.ARM64.result,HeapAlloc.ARM64.ptr,HeapFree.ARM64.ptr,HeapAlloc.ARM64.out,site.state,site.output] <;> rfl
  have frame : Same c s u.mem := by
    rw [raw,HeapAlloc.expected,plan]
    exact editsFrame e _ ok _ (Same.writeAt e h.frame (.inl ⟨472,by decide,by decide,by decide,rfl⟩) _)
  have mem : u.mem = heapView c.a c.frame f t.mem := by
    rw [raw]
    exact editsView (c:=c) _ _
  have beyond : Beyond c (t.mem.write64 (c.frame+472) (heapResult (messageHeap c.a.q f))) u.mem := by
    rw [mem]
    exact fun x no => (heapEffect e.geometry b _ _).1 x (fun hx => no (.inr (.inl hx)))
  have saved := Slots.keep e (h.saved.scratch e 472 (by decide) (by decide) (by decide) _) beyond

  obtain ⟨pc,amb,regs⟩ := abi
  have live := congrArg State.status amb
  have sp := congrArg State.sp amb
  have vectors := congrArg State.vregs amb
  change u.vregs = t.vregs at vectors
  have ctrl := congrArg retained amb
  change retained u = retained t at ctrl
  refine ⟨u,⟨entry,site,run⟩,⟨⟨live.trans h.live,frame,⟨ctrl.trans h.keep.1,?_,?_⟩,saved⟩,
    pc.trans site.link,sp.trans site.stack⟩,mem⟩
  · exact fun k lo hi => (regs k (by omega)).trans (h.keep.2.1 k lo hi)
  · intro k a d
    simpa only [State.readVReg128,vectors] using h.keep.2.2 k a d

end Libp2p.RpcMsg.ARM64
