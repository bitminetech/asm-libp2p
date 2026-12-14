import Proofs.PeerFindX86_64Begin

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintLength.X86_64 (ambient)
open MplexHeader (Span Disjoint)

variable {base : Val} {s : Cpu} {id : PeerID} {es : List Entry} {extent table : Nat}

set_option maxHeartbeats 1400000 in
theorem serial (h : Boundary base s extent table id es) :
    ∃ t events, Run base events s t ∧ Trace base s table id es events ∧
      ResultOK s t table id es ∧ ABI s t ∧ Outside s t := by
  obtain ⟨u,setup,start⟩ := beginLookup h
  have cursor : u.regs.r12 = u.regs.r15 + BitVec.ofNat 64 table := by
    rw [start.node]; exact start.slot
  obtain ⟨v,log,loop,trace,exit⟩ :=
    runLoop start.ctx h.targets start.pc cursor start.count start.rows
  have sp := exit.stack.trans start.stack
  have out := exit.output.trans start.out
  have frame := exit.frame
  rw [start.stack] at frame
  have before : Changes (bottom s) 176 s.mem v.mem :=
    start.frame.trans (frame.extend (off := 0) (BitVec.add_zero _).symm (by decide))
  have current := start.ctx.code.keep start.ctx.stack.code exit.frame
  have saved : Saved (v.regs.rsp + 104) s.regs (returnPC s) v.mem := by
    rw [sp,frameSaved]
    exact start.saved.agree (frame.agree (savedSpill s))
  have apart : Disjoint (v.regs.rsp + 104) 56 v.regs.r14 8 := by
    rw [sp,out]; exact h.outputApart
  have text : Disjoint base image.length v.regs.r14 8 := by rw [out]; exact h.outputCode.wrapper
  obtain ⟨t,done,⟨ret,live,regs,mem⟩,env⟩ :=
    finish base (returnPC s) v.regs s.regs v.mem current.wrapper saved text apart h.returnOK
      v ⟨exit.pc,exit.live,rfl,rfl⟩ current.wrapper
  have final := finish_regs v.regs s.regs sp
  rw [start.stack,start.ptr,start.slot] at trace
  rw [sp,out] at done
  rw [out,exit.value,search_reference] at mem
  refine ⟨t,_,(setup.append loop).append done,⟨log,trace,rfl⟩,?_,?_,?_⟩
  · rw [ResultOK,regs,mem]
    exact ⟨final.1,readSize_writeSize_q _ _ _⟩
  · rw [ABI,regs]
    obtain ⟨_,stack,bx,bp,c,n,o,k⟩ := final
    exact ⟨ret,live,stack,bx,bp,c,n,o,k,env.trans (exit.env.trans start.env)⟩
  · intro a away output
    rw [mem]
    exact (VarintPut.X86_64.writeN_frame _ _ _ _ 8 (fun i hi eq => output ⟨i,hi,eq⟩)).trans
      (before a away)

theorem Trace.bound {events : List Observation} (trace : Trace base s table id es events) :
    events.length ≤ 497 * es.length + 27 := by
  obtain ⟨body,h,rfl⟩ := trace
  have len := h.bound
  simp only [List.length_append]
  change 6 + 8 + body.length + 10 ≤ _
  omega

#print axioms serial
#print axioms Trace.bound

end Libp2p.PeerFind.X86_64
