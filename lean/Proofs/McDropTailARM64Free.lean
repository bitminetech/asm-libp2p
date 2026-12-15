import Proofs.McDropTailARM64Start
namespace Libp2p.McDropTail.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



def AfterFree (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b+32 ∧ t.mem = postFree b s q

def ToDel (b : Word) (s t : State) (q : Request) :=
  Fixed s t ∧ t.pc = b-1776 ∧ ptr t = cells (ptr s) q ∧ arg t = arg s+8 ∧
  t.readReg64 .x2 = table (ptr s) q ∧ t.readReg64 .lr = b+84 ∧ t.mem = postPush b s q

theorem Fixed.next (h : Fixed s t) (abi : HeapFree.ARM64.Preserved t u) : Fixed s u := by
  obtain ⟨live,sp,am,regs⟩ := h
  exact ⟨(congrArg State.status abi.2.1).trans live,(congrArg State.sp abi.2.1).trans sp,
    abi.2.1.trans am,fun i hi h29 h30 => (abi.2.2 i hi).trans (regs i hi h29 h30)⟩

theorem freeEntry (e : CallBoundary b s q) (nz : q.used ≠ 0) (h : ToFree b s t) :
    HeapFree.ARM64.CallBoundary (b-49296) t q.heap := by
  have d := e.free nz
  obtain ⟨⟨live,sp,_⟩,pc,base,key,lr,mem⟩ := h
  have st : Stable (localBytes s) s.mem t.mem := mem.symm ▸ spillStable s
  have code := HeapFree.ARM64.image_transport d.code
    (n:=t.mem) (fun j => st.2.2.2 _ (e.freeCode _ j.isLt))
  change HeapFree.ARM64.ptr t = ptr s at base
  change HeapFree.ARM64.arg t = arg s at key
  refine ⟨code,d.codeExtent,pc,live,d.valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [base,key]
    exact inputs d.fields (keep st e.argStack)
      (fun x hx => keep st (e.heapStack _ (HeapFree.totalSlots e.valid.heap x hx)))
  · rw [key]; exact st.2.1 _ _ d.request
  · rw [base]
    intro i hi
    exact ⟨st.2.1 _ _ (d.rights i hi).1,(st.2.2.1 _ _).trans (d.rights i hi).2⟩
  · rw [key]; exact d.requestSpan
  · rw [key]; exact d.requestAlignment
  · rw [base]; exact d.stateSpan
  · rw [base]; exact d.stateAlignment
  · rw [sp]; exact frameAligned e
  · unfold HeapFree.ARM64.owned
    rw [base,key,lr]
    exact d.separate
  · rw [lr]; exact d.returnOutside
  · rw [lr]
    simp only [Memory.canExec,Memory.allPerm,st.1]
    exact d.returnExecutable
  · rw [lr]; exact d.returnAlignment

theorem free (e : CallBoundary b s q) (nz : q.used ≠ 0) (h : ToFree b s t) :
    ∃ u, HeapFree.ARM64.Segment (b-49296) t (freeTrace b s q) u ∧ AfterFree b s u q := by
  obtain ⟨u,run,abi,_,mem,_⟩ := HeapFree.ARM64.verified (freeEntry e nz h)
  obtain ⟨fix,_,base,key,lr,m⟩ := h
  change HeapFree.ARM64.ptr t = ptr s at base
  change HeapFree.ARM64.arg t = arg s at key
  unfold HeapFree.ARM64.Run HeapFree.ARM64.events at run
  rw [base,key] at run
  unfold HeapFree.ARM64.result at mem
  rw [base,m] at mem
  exact ⟨_,run,fix.next abi,abi.1.trans lr,mem⟩

abbrev input (s : State) := s.readReg64 .x2

theorem delEntry (e : CallBoundary b s q) (nz : q.used ≠ 0) (h : ToDel b s t q) :
    IdxDel.ARM64.CallBoundary (b-1776) t q.del := by
  have d := e.del nz
  obtain ⟨⟨live,sp,_⟩,pc,idx,key,tab,lr,mem⟩ := h
  change input t = table (ptr s) q at tab
  have st : Stable (prior s q) s.mem t.mem := mem.symm ▸ pushed s b q
  have code := IdxDel.ARM64.image_transport d.code
    (n:=t.mem) (fun j => st.2.2.2 _ (e.delCode _ j.isLt))
  refine ⟨code,d.extent,pc,live,d.valid,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change IdxDel.Layout _ (ptr t) (arg t) (input t)
    rw [idx,key,tab]
    exact d.layout
  · change IdxDel.DataAt _ _ _ (ptr t) (arg t) (input t) _
    rw [idx,key,tab]
    exact transferred d.valid e.inputs d.data (fun _ h => st.read64 h)
      (fun _ h => PeerEvict.ARM64.agreeRead32 _ _ _ (fun j hj => st.2.2.2 _ (h j hj))) st.read8
  · intro j hj
    change t.mem.canRead (arg t + _) _ = true
    rw [key]
    exact st.2.1 _ _ (d.header j hj)
  · intro i hi
    change t.mem.canRead (IdxDel.cell (ptr t) i) _ = true
    rw [idx]
    exact st.2.1 _ _ (d.slot i hi)
  · intro i hi
    change t.mem.canWrite (IdxDel.cell (ptr t) i) _ = true
    rw [idx,st.2.2.1]
    exact d.writes i hi
  · intro x hx
    obtain ⟨a,z⟩ := d.rows x hx
    change IdxDel.ARM64.input t = table (ptr s) q at tab
    rw [tab]
    exact ⟨st.2.1 _ _ a,fun j hj => st.2.1 _ _ (z j hj)⟩
  · rw [sp]; exact frameAligned e
  · unfold IdxDel.ARM64.owned
    change ∀ a, Contains (ptr t) _ a → _ ∧ ¬Contains (t.readReg64 .lr) _ a ∧
      ¬Contains (arg t) _ a ∧ ¬Contains (input t) _ a
    rw [idx,lr,key,tab]
    exact d.separate
  · rw [lr]; exact d.outside
  · rw [lr]
    simp only [Memory.canExec,Memory.allPerm,st.1]
    exact d.returnExecutable
  · rw [lr]; exact d.returnAlignment

end Libp2p.McDropTail.ARM64
