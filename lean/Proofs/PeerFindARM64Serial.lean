import Proofs.PeerFindARM64Begin
import Proofs.PeerFindARM64Output

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

def endEvents (base : Address) (s : State) : List Event :=
  storeEvents base (s.readReg64 output) ++ restoreEvents base (frame s)

def result (table : Nat) (id : PeerID) (es : List Entry) :=
  BitVec.ofNat 64 (reference id table es)

structure Leaving (s u : State) (base value : Address) : Prop where
  pc : u.pc = site base 40
  live : u.status = .Running
  sp : u.sp = frame s
  out : u.readReg64 savedOutput = s.readReg64 output
  valueReg : u.readReg64 .x0 = value
  changes : FrameChanges (frame s) s.mem u.mem
  regs : Saved s (frame s) u.mem

structure Returned (s t : State) (value : Address) : Prop where
  pc : t.pc = s.readReg64 .lr
  live : t.status = s.status
  sp : t.sp = s.sp
  regs : Restored s t
  status : t.readReg64 .x0 = 0#64
  word : t.mem.read64 (s.readReg64 output) = value
  mem : ∃ m, FrameChanges (frame s) s.mem m ∧
    t.mem = m.write64 (s.readReg64 output) value

theorem finish_search {value : Address} (b : Boundary base s extent table id es)
    (h : Leaving s u base value) :
    ∃ t, Run base (endEvents base s) u t ∧ Returned s t value := by
  have write : u.mem.canWrite (u.readReg64 savedOutput) 8 = true := by
    rw [h.out,h.changes.write]; exact b.writeOutput
  obtain ⟨v,run,pc,live,sp,mem⟩ :=
    store_word h.pc h.live (h.changes.code b.code).self write
  rw [h.out,h.valueReg] at mem
  rw [h.out] at run
  have stack := sp.trans h.sp
  have st : StackGrant v.sp v.mem := by
    rw [stack,mem]; exact (h.changes.stack b.stack).store
  have image : HasImage base v.mem := by
    rw [mem]; exact image_write _ (h.changes.code b.code).self b.outputCode
  have saved' : Saved s v.sp v.mem := by
    rw [stack,mem]
    exact h.regs.transfer (Agree.write64 (fun _ _ => rfl) (stack_output b))
  obtain ⟨ready,events,ret,ok,same,top,z,regs⟩ :=
    restore s v pc live image st (by rw [stack,frame_pop]) saved'
  have run' := run_segment ready
  rw [events,stack] at run'
  refine ⟨_,run.append run',ret,ok.trans (live.trans b.live.symm),
    top,regs,z,?_,u.mem,h.changes,same.trans mem⟩
  rw [same,mem]
  exact VarintLength.ARM64.read64_after_write64 _ _ _

theorem loaded_search (l : Loaded base s table id es u) :
    ∃ v events, LoopTrace base (frame s) (s.readReg64 .x1) id (startSlot s table) es events ∧
      Run base events u v ∧ Leaving s v base (result table id es) := by
  obtain ⟨v,events,trace,run,pc,k,d,eq⟩ :=
    search_run l.ctx l.pc l.records l.num table (by rw [l.cur,l.node,startSlot])
  rw [l.sp,l.queryPtr,l.cur] at trace
  rw [l.sp,l.mem] at d
  rw [search_reference] at eq
  exact ⟨v,events,trace,run,pc,k.status.trans l.ctx.live,k.sp.trans l.sp,
    k.outputPtr.trans l.out,eq,(saved_changes _ _).trans d.toFrameChanges,
    (saved _ _).transfer d.saved⟩

def Trace (base : Address) (s : State) (table : Nat) (id : PeerID)
    (es : List Entry) (events : List Event) : Prop :=
  ∃ loop, LoopTrace base (frame s) (s.readReg64 .x1) id (startSlot s table) es loop ∧
    events = (beginEvents base s ++ loop) ++ endEvents base s

theorem serial (b : Boundary base s extent table id es) :
    ∃ t events, Trace base s table id es events ∧ Run base events s t ∧
      Returned s t (result table id es) := by
  obtain ⟨first,init,l⟩ := begin_search b
  obtain ⟨last,loop,trace,scan,h⟩ := loaded_search l
  obtain ⟨t,finish,post⟩ := finish_search b h
  exact ⟨t,_,⟨loop,trace,rfl⟩,(init.append scan).append finish,post⟩

theorem Trace.bound {events : List Event} (tr : Trace base s table id es events) :
    events.length ≤ 395 * es.length + 25 := by
  obtain ⟨loop,h,rfl⟩ := tr
  have n := h.bound
  simp only [beginEvents,endEvents,spillEvents,loadEvents,storeEvents,restoreEvents,
    List.length_append,List.length_cons,List.length_nil]
  omega

#print axioms serial
#print axioms Trace.bound
end Libp2p.PeerFind.ARM64
