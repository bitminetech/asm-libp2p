import Proofs.RpcMsgX86_64Reserve
import Models.RpcMsgX86_64Allocator
import Proofs.HeapAllocX86_64Equal
import Proofs.RpcMsgHeapMemory

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


private theorem editsFrame (e : Boundary rights c s) (xs : List HeapAlloc.Edit) (valid : Metadata c.a xs)
    (mem : Mem) (ok : Same c s mem) :
    Same c s (HeapAlloc.applyEdits poke c.a.state (c.frame+472) mem xs) := by
  induction xs generalizing mem with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨j,z,b,_⟩ := valid x (by simp)
    have w : c.a.editWord (c.a.state+word j) := fun _ hx => .inl (hx.slice b)
    rw [HeapAlloc.applyEdits,List.foldl_cons,z]
    exact ih valid.rest _ (Same.writeAt e ok (.inr w) _)

private theorem editsView  (xs : List HeapAlloc.Edit) (mem : Mem) :
    view (HeapAlloc.applyEdits poke c.a.state (c.frame+472) mem xs) =
      HeapAlloc.applyEdits Arm64.Memory.write64 c.a.state (c.frame+472) (view mem) xs := by
  induction xs generalizing mem with
  | nil => rfl
  | cons x xs ih =>
    simp only [HeapAlloc.applyEdits,List.foldl_cons]
    unfold HeapAlloc.applyEdits at ih
    rw [ih,writeView ]

theorem allocateCall (e : Boundary rights c s) (env : AllocEnvironment rights c s) {j : Nat} {seed : Word}
    (h : Held c s t) (site : AllocSite c t) (b : Bounded c.a.q.bytes.length f)
    (safe : Untouched c.a (view s.mem) (view t.mem)) (ready : Pending c.a c.frame (view t.mem) f j seed) :
    ∃ u, AllocRun rights c f t u ∧ At c s u (c.base+859) ∧
      (view u.mem) = heapView c.a c.frame f (view t.mem) := by
  have entry := env f (messageValid e.geometry b) t h.frame h.live site
    (heapInputs e.geometry (initialData e) safe ready)
  obtain ⟨tail,plan,ok,_⟩ := heapPlan e.geometry b

  obtain ⟨u,run,abi,_,post,_⟩ := HeapAlloc.X86_64.verified entry
  have raw : u.mem = HeapAlloc.expected poke c.a.state (c.frame+472) (messageHeap c.a.q f) t.mem := by
    rw [post,HeapAlloc.X86_64.result,HeapAlloc.X86_64.ptr,HeapAlloc.X86_64.out,site.state,site.output] <;> rfl
  have frame : Same c s u.mem := by
    rw [raw,HeapAlloc.expected,plan]
    exact editsFrame e _ ok _ (Same.writeAt e h.frame (.inl ⟨472,by decide,by decide,by decide,rfl⟩) _)
  have mem : (view u.mem) = heapView c.a c.frame f (view t.mem) := by
    rw [raw]
    exact editsView (c:=c) _ _
  have beyond : Beyond c ((view t.mem).write64 (c.frame+472) (heapResult (messageHeap c.a.q f))) (view u.mem) := by
    rw [mem]
    exact fun x no => (heapEffect e.geometry b _ _).1 x (fun hx => no (.inr (.inl hx)))
  have saved := Slots.keep e (h.saved.scratch e 472 (by decide) (by decide) (by decide) _) beyond

  obtain ⟨⟨a,b0,d,g,j0,k,fs,gs,xm,mx,mm⟩,pc,sp,live⟩ := abi
  have ctrl : kept u = kept t := by
    simp only [kept,ScoreMeshLeave.X86_64.saved,a,b0,d,g,j0,k,fs,gs,xm,mm,mx]
  exact ⟨u,⟨entry,site,run⟩,⟨⟨live,frame,ctrl.trans h.keep,saved⟩,
    pc.trans site.link,by rw [sp,site.stack];bv_omega⟩,mem⟩

end Libp2p.RpcMsg.X86_64
