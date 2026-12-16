import Proofs.StreamQueueInputs
import Proofs.StreamQueueARM64Start
namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



def AfterAlloc (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b+28 ∧ t.mem = postAlloc b s q

theorem Fixed.next (h : Fixed s t) (abi : GSAlloc.ARM64.Preserved t u) : Fixed s u := by
  obtain ⟨live,sp,am,regs⟩ := h
  exact ⟨(congrArg State.status abi.2.1).trans live,(congrArg State.sp abi.2.1).trans sp,
    abi.2.1.trans am,fun i hi h29 h30 => (abi.2.2 i hi).trans (regs i hi h29 h30)⟩

theorem allocEntry (e : CallBoundary b s q) (nz : q.count ≠ 0) (h : ToAlloc b s t) :
    GSAlloc.ARM64.CallBoundary (b-272) t q.heap := by
  have d := e.alloc nz
  obtain ⟨⟨live,sp,_⟩,pc,base,key,lr,mem⟩ := h
  have st : Stable (localBytes s) s.mem t.mem := mem.symm ▸ spillStable s
  have code := GSAlloc.ARM64.image_transport d.code
    (n:=t.mem) (fun j => st.2.2.2 _ (e.allocCode _ j.isLt))
  change GSAlloc.ARM64.ptr t = ptr s at base
  change GSAlloc.ARM64.out t = arg s at key
  refine ⟨code,d.codeExtent,pc,live,d.valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [sp]; exact frameAligned e
  · unfold GSAlloc.ARM64.arg
    rw [base,key]
    exact inputs d.valid d.fields (keep st (fun j hj x => e.countApart j hj (.inl x)))
      (fun i hi => keep st (e.heapStack i hi))
  · rw [base]; exact d.stateSpan
  · unfold GSAlloc.ARM64.arg; rw [key]; exact d.argSpan
  · rw [key]; exact d.outSpan
  · unfold GSAlloc.ARM64.arg; rw [base,key]; exact d.aligned
  · unfold GSAlloc.ARM64.arg GSAlloc.ARM64.owned; rw [base,key]; exact d.request
  · rw [base,key]; exact d.output
  · unfold GSAlloc.ARM64.arg; rw [key]; exact st.2.1 _ _ d.readArg
  · rw [key,st.2.2.1]; exact d.writeOut
  · rw [base]
    intro i hi
    exact ⟨st.2.1 _ _ (d.slotRights i hi).1,(st.2.2.1 _ _).trans (d.slotRights i hi).2⟩
  · unfold GSAlloc.ARM64.owned; rw [base,key,lr]; exact d.separate
  · rw [lr]; exact d.returnOutside
  · rw [lr]
    simp only [Memory.canExec,Memory.allPerm,st.1]
    exact d.returnExecutable
  · rw [lr]; exact d.returnAlignment

theorem alloc (e : CallBoundary b s q) (nz : q.count ≠ 0) (h : ToAlloc b s t) :
    ∃ u, GSAlloc.ARM64.Segment (b-272) t (allocTrace b s q) u ∧ AfterAlloc b s u q := by
  obtain ⟨u,run,abi,_,mem,_⟩ := GSAlloc.ARM64.verified (allocEntry e nz h)
  obtain ⟨fix,_,base,key,lr,m⟩ := h
  change GSAlloc.ARM64.ptr t = ptr s at base
  change GSAlloc.ARM64.out t = arg s at key
  unfold GSAlloc.ARM64.Run GSAlloc.ARM64.events at run
  have same : GSAlloc.ARM64.record (b-272) t q.heap = GSAlloc.ARM64.record (b-272) s q.heap := by
    funext action
    cases action <;> simp only [GSAlloc.ARM64.record,GSAlloc.ARM64.arg,base,key] <;> rfl
  rw [same] at run
  unfold GSAlloc.ARM64.result at mem
  rw [base,key,m] at mem
  exact ⟨_,run,fix.next abi,abi.1.trans lr,mem⟩


end Libp2p.StreamQueue.ARM64
