import Proofs.HeapAllocRISCV64Equal
import Proofs.ConnNewRISCV64Issue
import Proofs.ConnNewRISCV64Flags
import Proofs.ConnNewRISCV64Receive
import Proofs.ConnNewRISCV64Release
import Proofs.ConnNewRISCV64Install
import Proofs.ConnNewRISCV64Publish
noncomputable section
namespace Libp2p.ConnNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




theorem allocate (e : Boundary c p s) (need : needsHeap c.q) (l : Live c p s t 22)
    (mem : t.mem = (checked c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) :
    ∃ x y, SegmentAt c t (heapPath c) x ∧ HeapAlloc.RISCV64.Boundary c.alloc p x ∧
      HeapAlloc.RISCV64.Run c.alloc x y ∧ Live c p s y 28 ∧
      y.mem = (buffer c p (checked c p s)).mem ∧ y.regs.get? .x2 = some c.frame := by
  obtain ⟨x,pre,st,args,mx⟩ := issue e l mem sp state
  have entry := e.heapEntry need x st args mx
  obtain ⟨y,run,⟨sy,pc,_,my⟩,_⟩ := HeapAlloc.RISCV64.verified entry
  have localStable : Stable p x y := by
    refine ⟨?_,sy.tags,sy.effects,sy.cycles,sy.choices,sy.ordinary⟩
    intro i hi
    apply sy.registers
    cases i <;> first | rfl | contradiction
  have eq : y.mem = (buffer c p (checked c p s)).mem :=
    my.trans (HeapAlloc.RISCV64.sameWrites p c.state (c.frame+72) mx (HeapAlloc.reference c.q.heap))
  exact ⟨x,y,pre,entry,run,⟨st.trans localStable,
    keepImage e ((ownedChange e (heapRest e)).same eq) (fun _ g => g),pc⟩,eq,
    (sy.registers .x2 rfl).trans args.2.2.1⟩

theorem samePublish (c : Call) (p : Mapping) (eq : t.mem = u.mem) :
    (publish (storeWord p) c.state c.q t).mem = (publish (storeWord p) c.state c.q u).mem := by
  have h0 := storeEq eq (c.row+8) (c.q.flags) p
  have h1 := storeEq h0 (c.row+16) (-1) p
  have h2 := storeEq h1 (c.row+1520) (-1) p
  have h3 := storeEq h2 (c.row+1464) (-1) p
  have h4 := storeEq h3 (c.row+1544) (-1) p
  have h5 := storeEq h4 (c.row+64) (deadline c.q) p
  have h6 := storeEq h5 (c.state+1584) (c.q.live+1) p

  exact h6

def Finish (c : Call) (p : Mapping) (s t : Machine) :=
  ∃ v w, HeapRun c p t v ∧ (if offset c.q = 0 then v = w else SegmentAt c v (publishPath c) w) ∧
    Live c p s w 58 ∧ w.mem = (result c p s).mem ∧ w.regs.get? .x2 = some c.frame ∧
    Delta p c.rest (spills c p s) w

theorem tcp (e : Boundary c p s) (need : needsHeap c.q) (l : Live c p s t 22)
    (mem : t.mem = (checked c p s).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) : Finish c p s t := by
  obtain ⟨x,y,pre,entry,run,ly,my,sy⟩ := allocate e need l mem sp state
  obtain ⟨z,test,lz,mz,sz,bz,az,oz,rz,rxz⟩ := receiveHeap e ly my sy
  have nz := need.1
  have qu := need.2
  by_cases fail : rx c.q = 0#64
  · rw [if_neg (fun h => h fail)] at lz
    obtain ⟨v,rel,lv,mv,sv⟩ := releaseSlot e lz mz nz sz bz oz rz
    have off : offset c.q = 0 := if_pos ⟨qu,fail⟩
    refine ⟨v,v,?_,by rw [if_pos off],lv,?_,sv,?_⟩
    · rw [HeapRun,if_pos need]
      refine ⟨x,y,pre,entry,run,?_⟩
      erw [receivePath,if_pos fail]
      exact Segment.append test rel
    · erw [result,reference,if_neg nz,if_neg (fun h => h qu),if_pos fail]
      exact mv
    · have h := Delta.set e (heapRest e) (headerW e nz)
        (fun _ a => .inr (.inl (headerPart e nz a))) (header c.q &&& 0xffffffff)
      exact (Delta.set e h (outputW c) (fun _ a => .inr (.inr (outputPart e a))) 0).same mv
  rw [if_pos fail] at lz
  obtain ⟨v,ins,lv,mv,sv,bv,av,rv⟩ := installBuffer e lz sz bz az rz rxz nz
  have hz : Ready c p s (buffer c p (checked c p s)) :=
    ⟨heapRest e,(heapFixed e 704 (by decide)).trans e.inputs.handshake,
      (heapFixed e 1584 (by decide)).trans e.inputs.live⟩
  have pv := (Ready.putRow e (hz.same mz) nz 128 rfl (by decide) (rx c.q)).same mv
  obtain ⟨w,pub,lw,mw,sw,d⟩ := publishRow e lv nz pv sv bv av rv
  have off : offset c.q ≠ 0 := by rw [offset,if_neg (fun h => fail h.2)]; exact nz
  refine ⟨v,w,?_,by rw [if_neg off]; exact pub,lw,?_,sw,d⟩
  · rw [HeapRun,if_pos need]
    refine ⟨x,y,pre,entry,run,?_⟩
    erw [receivePath,if_neg fail]
    exact Segment.append test ins
  · erw [result,reference,if_neg nz,if_neg (fun h => h qu),if_neg fail]
    exact mw.trans (samePublish c p (mv.trans (storeEq mz (c.row+128) (rx c.q) p)))

theorem select (e : Boundary c p s) (l : Live c p s t 14)
    (mem : t.mem = (checked c p s).mem) (sp : t.regs.get? .x2 = some c.frame) :
    ∃ z, SegmentAt c t (selectPath c) z ∧ Finish c p s z := by
  obtain ⟨u,a,lu,mu,su,ru⟩ := testSlot e l mem sp
  by_cases nz : slot c.q = 0#64
  · rw [if_pos nz] at lu
    have no : ¬needsHeap c.q := fun h => h.1 nz
    have off : offset c.q = 0 := by unfold offset; split <;> first | rfl | exact nz
    refine ⟨u,by erw [selectPath,if_pos nz]; exact a,u,u,by rw [HeapRun,if_neg no],
      by rw [if_pos off],lu,?_,su,(slotRest e).same mu⟩
    erw [result,reference,if_pos nz]; exact mu
  rw [if_neg nz] at lu
  obtain ⟨z,f,lz,mz,sz,bz,az,rz⟩ := testFlags e lu mu su ru
  refine ⟨z,by erw [selectPath,if_neg nz]; exact Segment.append a f,?_⟩
  by_cases qu : quic c.q = 0#64
  · rw [if_neg (fun h => h qu)] at lz
    exact tcp e ⟨nz,qu⟩ lz mz sz bz
  rw [if_pos qu] at lz
  have no : ¬needsHeap c.q := fun h => qu h.2
  have off : offset c.q ≠ 0 := by rw [offset,if_neg (fun h => qu h.1)]; exact nz
  have ready : Ready c p s (checked c p s) :=
    ⟨slotRest e,(slotFixed e 704 (by decide)).trans e.inputs.handshake,
      (slotFixed e 1584 (by decide)).trans e.inputs.live⟩
  obtain ⟨w,pub,lw,mw,sw,d⟩ := publishRow e lz nz (ready.same mz) sz bz az rz
  refine ⟨z,w,by rw [HeapRun,if_neg no],by rw [if_neg off]; exact pub,lw,?_,sw,d⟩
  erw [result,reference,if_neg nz,if_pos qu]; exact mw.trans (samePublish c p mz)

end Libp2p.ConnNew.RISCV64
