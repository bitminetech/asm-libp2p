import Proofs.RpcMsgRISCV64Reserve
import Models.RpcMsgRISCV64Allocator
import Proofs.HeapAllocRISCV64Equal
import Proofs.RpcMsgHeapMemory
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


private theorem editsFrame (e : Boundary c p s) (xs : List HeapAlloc.Edit) (valid : Metadata c.a xs)
    (mem : Machine) (ok : Same c p s mem) :
    Same c p s (HeapAlloc.applyEdits (storeWord p) c.a.state (c.frame+472) mem xs) := by
  induction xs generalizing mem with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨j,z,b,_⟩ := valid x (by simp)
    have w : c.a.editWord (c.a.state+word j) := fun _ hx => .inl (hx.slice b)
    rw [HeapAlloc.applyEdits,List.foldl_cons,z]
    exact ih valid.rest _ (Same.store e ok (.inr w) _)

private theorem editsView (e : Boundary c p s) (xs : List HeapAlloc.Edit) (mem : Machine) :
    view p (HeapAlloc.applyEdits (storeWord p) c.a.state (c.frame+472) mem xs) =
      HeapAlloc.applyEdits Arm64.Memory.write64 c.a.state (c.frame+472) (view p mem) xs := by
  induction xs generalizing mem with
  | nil => rfl
  | cons x xs ih =>
    simp only [HeapAlloc.applyEdits,List.foldl_cons]
    unfold HeapAlloc.applyEdits at ih
    rw [ih,writeView e]

private theorem allocVolatile (k : Register) (hk : volatile k = false) :
    HeapAlloc.RISCV64.volatile k = false := by
  cases k <;> first | rfl | contradiction

theorem allocateCall (e : Boundary c p s) (env : AllocEnvironment c p s) {j : Nat} {seed : Word}
    (h : Held c p s t) (site : AllocSite c t) (b : Bounded c.a.q.bytes.length f)
    (safe : Untouched c.a (view p s) (view p t)) (ready : Pending c.a c.frame (view p t) f j seed) :
    ∃ u, AllocRun c p f t u ∧ At c p s u (c.base+704) ∧
      (view p u) = heapView c.a c.frame f (view p t) := by
  have entry := env f (messageValid e.geometry b) t h.stable h.frame site
    (heapInputs e.geometry (initialData e) safe ready)
  obtain ⟨tail,plan,ok,_⟩ := heapPlan e.geometry b

  obtain ⟨u,run,⟨live,pc,_,post⟩,_⟩ := HeapAlloc.RISCV64.verified entry
  have raw : u.mem = (HeapAlloc.expected (storeWord p) c.a.state (c.frame+472) (messageHeap c.a.q f) t).mem := post
  have frame : Same c p s u := by
    intro x ord no
    rw [raw,HeapAlloc.expected,plan]
    have held := Same.store e h.frame (x:=c.frame+472) (.inl ⟨472,by decide,by decide,by decide,rfl⟩) (heapResult (messageHeap c.a.q f))
    have finalFrame := editsFrame e tail ok _ held
    exact finalFrame x ord no
  have mem : view p u = heapView c.a c.frame f (view p t) := by
    rw [viewEq raw]
    exact editsView e (HeapAlloc.reference (messageHeap c.a.q f)) t
  have beyond : Beyond c ((view p t).write64 (c.frame+472) (heapResult (messageHeap c.a.q f))) (view p u) := by
    rw [mem]
    exact fun x no => (heapEffect e.geometry b _ _).1 x (fun hx => no (.inr (.inl hx)))
  have saved := Slots.keep e (h.saved.scratch e 472 (by decide) (by decide) (by decide) _) beyond

  have stable : Stable p s u := by
    refine ⟨?_,live.tags.trans h.stable.tags,live.effects.trans h.stable.effects,live.cycles.trans h.stable.cycles,
      live.choices.trans h.stable.choices,h.stable.ordinary.trans live.ordinary,?_⟩
    · intro k hk fc ms
      have small := allocVolatile k hk
      exact (live.registers _ small).trans (h.stable.registers _ hk fc ms)
    · rw [live.registers .fcsr rfl,live.registers .mstatus rfl];exact h.stable.control
  exact ⟨u,⟨entry,site,run⟩,⟨⟨stable,frame,saved⟩,pc,(live.registers .x2 rfl).trans site.stack⟩,mem⟩

end Libp2p.RpcMsg.RISCV64
