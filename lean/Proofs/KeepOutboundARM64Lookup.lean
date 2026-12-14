import Proofs.KeepOutboundARM64LookupTrace

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

theorem invoke (e : Entry c s) (h : Body c s q t) (call : Fin 3)
    (pc : t.pc = atSite c.base (setupSite call))
    (ix : (t.readReg64 (lookupIndex call)).toNat = i)
    {bit : Bool} (known : Classified c.input.outbound q.peers i bit) :
    ∃ u, Steps c (invokeTrace c call q.peers i) t u ∧ Body c s q u ∧ u.pc = atSite c.base ((lookupSite call).val + 2) ∧
      u.readReg64 .x0 = ListOutbound.outcome bit := by
  have ind : setupIndex t = c.stackAt 12 := by rw [setupIndex,h.sp]; rfl
  have out : setupResult t = c.stackAt 13 := by rw [setupResult,h.sp]; rfl
  have w : t.mem.canWrite (setupIndex t) 8 = true := by
    rw [ind]; exact h.data.frame.writable _ _ (e.stackWrite _ (by decide))
  obtain ⟨u,run,atCall,live,mem,sp,arr,idx,node,dst,regs⟩ :=
    lookup_setup call h.data.frame.image h.running pc (h.aligned e) w (ind.symm ▸ noStackCode e (k:=12) (by decide))
  rw [ind] at mem idx
  rw [out] at dst
  have d : Data c s q.peers u.mem := by
    rw [mem];exact h.data.temp e (by decide) (by decide) _
  have mid := h.update d live sp regs
  have stored : (u.mem.read64 (c.stackAt 12)).toNat = i := by rw [mem,read64_after_write64,ix]
  have result : setupResult u = c.stackAt 13 := by rw [setupResult,mid.sp];rfl
  have lr : (jumpToLookup c.base u).readReg64 .lr = atSite c.base (lookupSite call).val + 4 :=
    congrArg (· + (4:Address)) atCall
  obtain ⟨entry,value⟩ := contract (t:=jumpToLookup c.base u) e call d live rfl
    (arr.trans h.array) idx (node.trans h.node) dst mid.sp lr stored known
  have read : u.mem.canRead (setupResult u) 8 = true := by
    rw [result];exact d.frame.readable _ _ (e.stackRead _ (by decide))
  obtain ⟨v,ret,pc',live',sp',mem',val,high⟩ :=
    lookup_resumes call d.frame.image live atCall entry (dst.trans result.symm) read
      (mid.aligned e) (result.symm ▸ noStackCode e (k:=13) (by decide))
  have d' : Data c s q.peers v.mem := by
    rw [mem',result];exact d.temp e (by decide) (by decide) _
  have traceEq := lookupTraceEq (t:=jumpToLookup c.base u) e d (arr.trans h.array) idx
    (node.trans h.node) dst stored known
  rw [traceEq,result] at ret
  rw [h.sp] at run
  exact ⟨v,⟨run.retire.append ret,invokeSafe e call d.perm known⟩,
    mid.update d' live' sp' high,pc',val.trans value⟩

end Libp2p.KeepOutbound.ARM64
