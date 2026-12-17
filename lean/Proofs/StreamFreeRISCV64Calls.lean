import Proofs.StreamFreeRISCV64Start
import Proofs.HeapFreeRISCV64Equal
noncomputable section
namespace Libp2p.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem widenStreamReset (st : StreamReset.RISCV64.Stable p s t) : Stable p s t :=
  ⟨fun r h => st.registers r (by cases r <;> first | rfl | contradiction),
   st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩

theorem widenHeapFree (st : HeapFree.RISCV64.Stable p s t) : Stable p s t :=
  ⟨fun r h => st.registers r (by cases r <;> first | rfl | contradiction),
   st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩

theorem sameReset (c : Call) (p : Mapping) (eq : t.mem = u.mem) :
    (StreamReset.RISCV64.result c.queue p t).mem = (StreamReset.RISCV64.result c.queue p u).mem := by
  unfold StreamReset.RISCV64.result
  apply StreamReset.RISCV64.sameResult
  unfold StreamReset.RISCV64.spills StreamReset.RISCV64.initialFrame
  apply storeEq
  apply storeEq
  exact storeEq eq _ _ _

theorem releaseRun (e : Boundary c p s) :
    ∃ x y z u v w, SegmentAt c s (startPath c) x ∧ StreamReset.RISCV64.Boundary c.queue p x ∧
      StreamReset.RISCV64.Run c.queue p x y ∧ SegmentAt c y (rpcPath c) z ∧
      HeapFree.RISCV64.Boundary c.rpc p z ∧ HeapFree.RISCV64.Run c.rpc z u ∧
      SegmentAt c u (propsPath c) v ∧ HeapFree.RISCV64.Boundary c.props p v ∧
      HeapFree.RISCV64.Run c.props v w ∧ Live c p s w 13 ∧ w.mem = (released c p s).mem ∧
      Delta p c.edits (spills c p s) w ∧ w.regs.get? .x2 = some c.frame := by
  obtain ⟨x,entry,sx,ax,mx⟩ := startRun e
  have bx := e.resetEntry x sx ax mx
  obtain ⟨y,queue,sy,py,sp,_,_,my,foot⟩ := StreamReset.RISCV64.verified bx
  have qy : y.mem = (queued c p s).mem := my.trans (sameReset c p mx)
  have dy : Delta p c.edits (spills c p s) y := by
    have dx : Delta p c.edits (spills c p s) x := (Delta.refl _ _ _).same mx
    exact dx.chain (Q:=c.queue.owned) foot (fun _ h => h)
  have ly : Live c p s y 5 :=
    ⟨sx.trans (widenStreamReset sy),keepImage e (ownedChange e dy) (fun _ g => g),py⟩
  obtain ⟨z,rpc,sz,az,mz⟩ := prepareRpc e ly qy dy sp
  have bz := e.rpcEntry z sz az mz
  obtain ⟨u,first,su,pu,spu,_,_,mu⟩ := HeapFree.RISCV64.verified bz
  have qu : u.mem = (freed c p s).mem :=
    mu.trans (HeapFree.RISCV64.sameWrites p c.state mz _)
  have du : Delta p c.edits (spills c p s) u := by
    have dz : Delta p c.edits (spills c p s) z := dy.same (mz.trans qy.symm)
    refine dz.chain (Q:=c.rpc.owned) (HeapFree.RISCV64.footprint bz mu) ?_
    intro a h
    left
    change (Region.mk c.state c.q.rpc.extent).Contains a at h
    simpa only [Call.stateMem,Request.extent,HeapFree.Request.extent,HeapFree.Request.capacity,e.valid.heap.1,e.valid.heap.2.2.1] using h
  have lu : Live c p s u 9 :=
    ⟨sz.trans (widenHeapFree su),keepImage e (ownedChange e du) (fun _ g => g),pu⟩
  obtain ⟨v,props,sv,av,mv⟩ := prepareProps e lu qu du spu
  have bv := e.proposalsEntry v sv av mv
  obtain ⟨w,last,sw,pw,spw,_,_,mw⟩ := HeapFree.RISCV64.verified bv
  have qw : w.mem = (released c p s).mem :=
    mw.trans (HeapFree.RISCV64.sameWrites p c.state mv _)
  have dw : Delta p c.edits (spills c p s) w := by
    have dv : Delta p c.edits (spills c p s) v := du.same (mv.trans qu.symm)
    refine dv.chain (Q:=c.props.owned) (HeapFree.RISCV64.footprint bv mw) ?_
    intro a h
    left
    change (Region.mk c.state c.q.proposals.extent).Contains a at h
    simpa only [Call.stateMem,Request.extent,HeapFree.Request.extent,HeapFree.Request.capacity,e.valid.heap.2.1,e.valid.heap.2.2.2] using h
  exact ⟨x,y,z,u,v,w,entry,bx,queue,rpc,bz,first,props,bv,last,
    ⟨sv.trans (widenHeapFree sw),keepImage e (ownedChange e dw) (fun _ g => g),pw⟩,qw,dw,spw⟩

end Libp2p.StreamFree.RISCV64
