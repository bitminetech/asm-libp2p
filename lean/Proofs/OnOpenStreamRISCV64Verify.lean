import Proofs.OnOpenStreamRISCV64LookupCall
import Proofs.OnOpenStreamRISCV64AttemptCall
import Proofs.OnOpenStreamRISCV64PathSave
import Proofs.OnOpenStreamRISCV64PathCheck
import Proofs.OnOpenStreamRISCV64PathInspect
import Proofs.OnOpenStreamRISCV64PathPrepare
import Proofs.OnOpenStreamRISCV64PathReserve
import Proofs.OnOpenStreamRISCV64PathPrepareCopy
import Proofs.OnOpenStreamRISCV64PathSubmit
import Proofs.OnOpenStreamRISCV64PathInspectOpen
import Proofs.OnOpenStreamRISCV64Failure
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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

open SeenFind (AtByte)


local instance placed : Peer.RISCV64.Placement := peerPlacement

def Done (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧
  Matches c p s t ∧ Delta p c.owned s t

variable {h : Machine}

theorem selectedRun (e : Boundary c p s) (sel : selected c.q) (f : Searched c p s h)
    (d : Effects c p h) (prev : Delta p c.rest (spills c p s) (allocate c p h))
    (l : Live c p s t 38) (mem : t.mem = (allocate c p h).mem)
    (sp : t.regs.get? .x2 = some c.frame) (ptr : t.regs.get? .x12 = some (allocation c.q)) :
    ∃ u, Chain c p t u (streamRoute c) ∧ Done c p s u ∧ Correct c.q := by
  obtain ⟨a,prep,h1,x1⟩ := stepPrepareCopy e (heapSlot80 e d) l mem (prev.same mem) sp ptr
  obtain ⟨m,cp,l2,cm,d2,sp2⟩ := copyCall e sel f d prev h1 x1
  have r40 := (copyKeep e sel cm 40 (by decide)).trans (copySlot40 e d)
  have r48 := (copyKeep e sel cm 48 (by decide)).trans (copySlot48 e d)
  have r56 := (copyKeep e sel cm 56 (by decide)).trans (copySlot56 e sel.1)
  have r64 := (copyKeep e sel cm 64 (by decide)).trans (copySlot64 e d)
  obtain ⟨b,sub,h3,x3⟩ := stepSubmit e sel r48 r56 r64 l2 rfl d2 sp2
  obtain ⟨g,att,l4,m4,d4,sp4,v,ok,reason⟩ := attemptCall e sel f cm d2 r40 h3 x3
  obtain ⟨j,chk,l5,m5,sp5⟩ := stepInspectOpen e v l4 m4 sp4
  obtain ⟨⟨nz,ph⟩,al⟩ := sel
  change Live c p s j (if opened c.q ≠ 0 then 87 else 68) at l5
  by_cases z : opened c.q = 0
  · rw [if_neg (fun a => a z)] at l5
    have bad : failed c.q := by simp only [failed,outcome,if_neg nz,if_neg (fun (a : phase c.q ≠ 6) => a ph),if_neg al,if_pos z]; decide
    have pend : Pending c p h (attempt c p m c.q.stream) := by
      simp only [Pending,if_neg nz,if_neg (fun (a : phase c.q ≠ 6) => a ph),if_neg al]
      exact ⟨m,cm,rfl⟩
    obtain ⟨u,tail,st,pc,stack,lr,code,eq,safe⟩ := onFailure e bad f pend d4 reason l5 m5 sp5
    refine ⟨u,?_,⟨st,pc,stack,lr,code,⟨h,m,f,fun _ => cm,?_⟩,safe⟩,ok⟩
    · unfold streamRoute
      rw [if_pos z]
      exact ⟨a,prep,m,cp,b,sub,g,att,j,chk,tail⟩
    · simp only [result,reference,if_neg nz,if_neg (fun (a : phase c.q ≠ 6) => a ph),if_neg al,if_pos z]
      exact eq
  · rw [if_pos z] at l5
    obtain ⟨u,done,st,pc,stack,lr,code,eq,safe⟩ := finish e l5 sp5 (d4.same m5)
    refine ⟨u,?_,⟨st,pc,stack,lr,code,⟨h,m,f,fun _ => cm,?_⟩,safe⟩,ok⟩
    · unfold streamRoute
      rw [if_neg z]
      exact ⟨a,prep,m,cp,b,sub,g,att,j,chk,u,done,rfl⟩
    · simp only [result,reference,if_neg nz,if_neg (fun (a : phase c.q ≠ 6) => a ph),if_neg al,if_neg z]
      exact eq.trans m5

theorem heapRun (e : Boundary c p s) (ok : online c.q) (f : Searched c p s h)
    (l : Live c p s t 25) (mem : t.mem = (connected c p h).mem)
    (sp : t.regs.get? .x2 = some c.frame) (ptr : t.regs.get? .x10 = some c.state) :
    ∃ u, Chain c p t u (heapRoute c) ∧ Done c p s u ∧ Correct c.q := by
  obtain ⟨a,prep,h1,x1⟩ := stepPrepare e l mem ((connectedRest e f).same mem) sp ptr
  obtain ⟨b,alloc,l2,m2,sp2,d,prev⟩ := allocateCall e ok f h1 x1
  obtain ⟨g,chk,l3,m3,sp3,r⟩ := stepReserve e (allocationValue e ok h) l2 m2 sp2
  change Live c p s g (if allocation c.q = 0 then 68 else 38) at l3
  by_cases z : allocation c.q = 0
  · rw [if_pos z] at l3
    have bad : failed c.q := by simp only [failed,outcome,if_neg ok.1,if_neg (fun (a : phase c.q ≠ 6) => a ok.2),if_pos z]; decide
    have pend : Pending c p h (allocate c p h) := by simp only [Pending,if_neg ok.1,if_neg (fun (a : phase c.q ≠ 6) => a ok.2),if_pos z]
    obtain ⟨u,tail,st,pc,stack,lr,code,eq,safe⟩ := onFailure e bad f pend prev (heapSlot40 e d) l3 m3 sp3
    have no : ¬selected c.q := fun a => a.2 z
    refine ⟨u,?_,⟨st,pc,stack,lr,code,⟨h,h,f,fun a => (no a).elim,?_⟩,safe⟩,
      correct e.valid (fun a => (no a).elim)⟩
    · unfold heapRoute
      rw [if_pos z]
      exact ⟨a,prep,b,alloc,g,chk,tail⟩
    · simp only [result,reference,if_neg ok.1,if_neg (fun (a : phase c.q ≠ 6) => a ok.2),if_pos z]
      exact eq
  · rw [if_neg z] at l3
    obtain ⟨u,tail,done,good⟩ := selectedRun e ⟨ok,z⟩ f d prev l3 m3 sp3 r
    refine ⟨u,?_,done,good⟩
    unfold heapRoute
    rw [if_neg z]
    exact ⟨a,prep,b,alloc,g,chk,tail⟩

theorem verified (e : Boundary c p s) : ∃ t, Run c p s t ∧ Done c p s t ∧ Correct c.q := by
  obtain ⟨a,save,h1,x1⟩ := stepSave e
  obtain ⟨h,lookup,l1,f,sp1⟩ := lookupCall e h1 x1
  obtain ⟨b,chk,l2,m2,sp2,r⟩ := stepCheck e f.1 l1 rfl sp1
  change Live c p s b (if peer c.q = 0 then 68 else 12) at l2
  by_cases z : peer c.q = 0
  · rw [if_pos z] at l2
    have bad : failed c.q := by simp only [failed,outcome,if_pos z]; decide
    have pend : Pending c p h h := by simp only [Pending,if_pos z]
    obtain ⟨u,tail,st,pc,stack,lr,code,eq,safe⟩ := onFailure e bad f pend (lookupRest e f) (initialReason e f) l2 m2 sp2
    have no : ¬selected c.q := fun a => a.1.1 z
    refine ⟨u,?_,⟨st,pc,stack,lr,code,⟨h,h,f,fun a => (no a).elim,?_⟩,safe⟩,correct e.valid (fun a => (no a).elim)⟩
    · unfold Run route
      rw [if_pos z]
      exact ⟨a,save,h,lookup,b,chk,tail⟩
    · simp only [result,reference,if_pos z]
      exact eq
  rw [if_neg z] at l2
  obtain ⟨owner,table,header⟩ := beforeAlloc e f z
  obtain ⟨g,inspect,l3,m3,sp3,ptr⟩ := stepInspect e z owner table header l2 m2 ((lookupRest e f).same m2) sp2 r
  change Live c p s g (if phase c.q ≠ 6 then 68 else 25) at l3
  by_cases ph : phase c.q ≠ 6
  · rw [if_pos ph] at l3
    have bad : failed c.q := by simp only [failed,outcome,if_neg z,if_pos ph]; decide
    have pend : Pending c p h (connected c p h) := by simp only [Pending,if_neg z,if_pos ph]
    have why : loadWord p (connected c p h) (c.frame+40) = 6 :=
      (apartWord e h 40 48 (by decide) (by decide) (by decide) (by decide) (conn c.q)).trans (initialReason e f)
    obtain ⟨u,tail,st,pc,stack,lr,code,eq,safe⟩ := onFailure e bad f pend (connectedRest e f) why l3 m3 sp3
    have no : ¬selected c.q := fun a => ph a.1.2
    refine ⟨u,?_,⟨st,pc,stack,lr,code,⟨h,h,f,fun a => (no a).elim,?_⟩,safe⟩,correct e.valid (fun a => (no a).elim)⟩
    · unfold Run route
      rw [if_neg z,if_pos ph]
      exact ⟨a,save,h,lookup,b,chk,g,inspect,tail⟩
    · simp only [result,reference,if_neg z,if_pos ph]
      exact eq
  rw [if_neg ph] at l3
  obtain ⟨u,tail,done,good⟩ := heapRun e ⟨z,Classical.byContradiction ph⟩ f l3 m3 sp3 ptr
  refine ⟨u,?_,done,good⟩
  unfold Run route
  rw [if_neg z,if_neg ph]
  exact ⟨a,save,h,lookup,b,chk,g,inspect,tail⟩

end Libp2p.OnOpenStream.RISCV64
