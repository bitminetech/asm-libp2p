import Proofs.OnStreamWriteX86_64Nested
namespace Libp2p.OnStreamWrite.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
attribute [local instance] AppStream.X86_64.fixedPlacement AppStream.X86_64.fixedStream
open StreamQueue.X86_64 (weaken self)

theorem resumeLive {pc lr x y : Word}
    (args : ChildArgs s t m pc lr x y) (kept : Kept s t) (abi : Preserved t u) :
    Live s u lr := by
  obtain ⟨_,_,_,_,_,sp,mem⟩ := args
  obtain ⟨g,ret,stack,status⟩ := abi
  refine ⟨ret.trans ?_,status,stack.trans ?_,?_⟩
  · unfold OnStreamWrite.X86_64.ret
    rw [mem,sp]
    exact stored m (slot s) lr
  · rw [sp,slot,BitVec.sub_add_cancel]
  · unfold Kept at *
    simp only [g,kept,and_self]

theorem belowFrame {a : Val} (s : Cpu) (i n : Nat) (hi : i ≤ 128) (hn : n ≤ i)
    (h : Region (slot s-word i) n a) : Region (slot s-128) 136 a := by
  rw [show slot s - word i = slot s - 128 + word (128 - i) by unfold word; bv_omega] at h
  exact sub (128 - i) (by omega) h

theorem enqueueEffect (e : Boundary r b s q) (a : Active q) (f : Fits q)
    (args : ChildArgs s t (prepared s q (marked b s q)) (b+69664) (b+121) (frame s+24) (arg s+32))
    (out : u.mem = StreamQueue.X86_64.result (b+69664) t q.queue)
    (foot : StreamQueue.X86_64.Footprint t u q.queue) :
    Stable (Rest s q) (saved s) u.mem ∧ u.mem = enqueue b s q (marked b s q) := by
  obtain ⟨_,_,p,x,y,sp,mem⟩ := args
  constructor
  · have h := restStack (markedStable e) q
    have h1 := wrote h (p:=frame s+24) (v:=0) (fun _ a => .inr (.inl (innerWord s 0 (by decide) a)))
    have h2 := wrote h1 (p:=frame s+32) (v:=count q) (fun _ a => .inr (.inl (innerWord s 8 (by decide) a)))
    have h3 : Stable (Rest s q) (saved s) t.mem := by
      rw [mem]
      exact wrote h2 (p:=slot s) (v:=b+121) (fun _ a => .inl (slotWord s a))
    apply chain h3
    apply weaken (P:=StreamQueue.X86_64.owned t q.queue) foot
    rintro addr (localW|w)
    · left
      unfold StreamQueue.X86_64.localBytes StreamQueue.X86_64.slot StreamQueue.X86_64.frame at localW
      rw [sp,show slot s - 56#64 - 8#64 = slot s - word 64 by unfold word; bv_omega] at localW
      exact belowFrame s 64 64 (by decide) (by decide) localW
    · change StreamQueue.Writes (ptr t) (arg t) q.queue addr at w
      rw [p,x] at w
      rcases e.queueWrites a f addr w with g|g
      · exact .inr (.inr (.inl g))
      · exact .inr (.inl (innerWord s 0 (by decide) g))
  · rw [out]
    simp only [ptr,arg,actions] at p x y
    simp only [enqueue,child,StreamQueue.X86_64.result,StreamQueue.X86_64.spill,
      StreamQueue.X86_64.triple,StreamQueue.X86_64.pair,StreamQueue.X86_64.slot,
      StreamQueue.X86_64.frame,StreamQueue.X86_64.ptr,StreamQueue.X86_64.arg,
      StreamQueue.X86_64.src,p,x,y,sp,mem,ptr,arg,actions]

theorem abortChanges (e : Boundary r b s q) (bad : Reject q)
    (h : Stable (Rest s q) (saved s) (beforeAbort b s q))
    (args : ChildArgs s t (write (beforeAbort b s q) (frame s+56) 4)
      (b-2096) (b+154) (frame s+40) (actions s))
    (out : u.mem = StreamAbort.X86_64.result (b-2096) t q.abort)
    (foot : StreamAbort.X86_64.Footprint t u q.abort) :
    Stable (Rest s q) (saved s) u.mem ∧ u.mem = abort b s q (beforeAbort b s q) := by
  obtain ⟨_,_,p,_,y,sp,mem⟩ := args
  constructor
  · have h1 := wrote h (p:=frame s+56) (v:=4) (fun _ a => .inr (.inl (innerWord s 32 (by decide) a)))
    have h2 : Stable (Rest s q) (saved s) t.mem := by
      rw [mem]
      exact wrote h1 (p:=slot s) (v:=b+154) (fun _ a => .inl (slotWord s a))
    apply chain h2
    apply weaken (P:=StreamAbort.X86_64.owned t q.abort) foot
    have d : StreamAbort.X86_64.frame t = slot s - word 16 := by
      unfold StreamAbort.X86_64.frame word; rw [sp]; bv_omega
    rintro addr (localW|act|state|nested)
    · unfold StreamAbort.X86_64.localBytes at localW
      rw [d] at localW
      exact .inl (belowFrame s 16 16 (by decide) (by decide) localW)
    · exact .inr (.inr (.inr (y ▸ (show Region (actions t) q.abort.failure.extent addr from act))))
    · change Region (ptr t) q.abort.reset.heap.extent addr at state
      rw [p,e.valid.resetExtent bad] at state
      exact .inr (.inr (.inl state))
    · rw [d,show slot s - word 16 - 32 = slot s - word 48 by unfold word; bv_omega] at nested
      exact .inl (belowFrame s 48 32 (by decide) (by decide) nested)
  · rw [out]
    simp only [ptr,actions] at p y
    simp only [abort,child,StreamAbort.X86_64.result,StreamReset.X86_64.result,
      show ∀ (b : Word) (t : Cpu), StreamReset.X86_64.marshal b t =
        fun m off => StreamReset.X86_64.write (StreamReset.X86_64.write m (StreamReset.X86_64.slot t) off)
          (StreamReset.X86_64.frame t) (b+50) from fun _ _ => rfl,StreamReset.X86_64.spills,StreamReset.X86_64.initialFrame,
      StreamReset.X86_64.slot,StreamReset.X86_64.frame,StreamAbort.X86_64.nested,
      StreamAbort.X86_64.linked,StreamAbort.X86_64.pending,StreamAbort.X86_64.frame,
      StreamAbort.X86_64.actions,Cpu.setReg,Regs.set,Regs.get,Value.writeView,ShellSize.X86_64.trunc_quad,Bool.false_eq_true,if_false,p,y,sp,mem,ptr,actions]

end Libp2p.OnStreamWrite.X86_64
