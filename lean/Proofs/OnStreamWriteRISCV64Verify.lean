import Proofs.OnStreamWriteRISCV64Abort
import Proofs.OnStreamWriteRISCV64Queue
import Proofs.OnStreamWriteRISCV64Offset
import Proofs.OnStreamWriteRISCV64Flags
import Proofs.OnStreamWriteRISCV64Limit
import Proofs.OnStreamWriteRISCV64Restore
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

variable {z : Machine}

def Finish (c : Call) (p : Mapping) (s z t : Machine) :=
  ∃ u v, QueueRun c p t u ∧ AbortRun c p u v ∧ Live c p s v 35 ∧
    v.mem = (result c p z).mem ∧ v.regs.get? .x2 = some c.frame ∧ Delta p c.rest (spills c p s) v

theorem stopped (e : Boundary c p s) (check : CheckMem c p s z) (off : ¬Active c.q)
    (live : Live c p s t 35) (mem : t.mem = z.mem) (sp : t.regs.get? .x2 = some c.frame) :
    Finish c p s z t := by
  have a : ¬(Active c.q ∧ Fits c.q) := fun h => off h.1
  have r : ¬Reject c.q := fun h => off h.1
  have k := (outcome e.valid).2.1.mpr off
  refine ⟨t,t,by rw [QueueRun,if_neg a],by rw [AbortRun,if_neg r],live,?_,sp,(checkRest check).same mem⟩
  simp [result,reference,k,mem]

theorem proceedActive (e : Boundary c p s) (check : CheckMem c p s z) (a : Active c.q)
    (live : Live c p s t (if limit c.q < total c.q then 29 else 23))
    (mem : t.mem = (marked c p z).mem) (sp : t.regs.get? .x2 = some c.frame)
    (state : t.regs.get? .x10 = some c.state) (req : t.regs.get? .x11 = some c.request)
    (bytes : t.regs.get? .x14 = some (count c.q)) : Finish c p s z t := by
  have d : Delta p c.rest (spills c p s) t :=
    (putTail e (checkRest check) 64 (by decide) (by decide) (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) : c.writable (c.frame+64)) c.q.row.handle).same mem
  by_cases high : limit c.q < total c.q
  · have f : ¬Fits c.q := fun f => (below e.valid a).mpr f high
    rw [if_pos high] at live
    have eq : t.mem = (beforeAbort c p z).mem := by rw [beforeAbort,if_pos high,mem]
    obtain ⟨v,run,ready,m,stack,delta⟩ := issueAbort e check ⟨a,.inl f⟩ live sp eq d
    refine ⟨t,v,by rw [QueueRun,if_neg (show ¬(Active c.q ∧ Fits c.q) from fun w => f w.2)],
      run,ready,?_,stack,delta⟩
    rw [m,beforeAbort,if_pos high,result,reference,(outcome e.valid).2.2.1.mpr ⟨a,f⟩]
    rfl
  have f := (below e.valid a).mp high
  rw [if_neg high] at live
  obtain ⟨u,run,ready,m,stack,delta⟩ := issueQueue e check a f live sp state req bytes mem d
  have ok := (StreamQueue.correct (e.valid.queue a f)).1
  by_cases zero : StreamQueue.status c.q.queue = 0
  · rw [if_pos zero] at ready
    have r : ¬Reject c.q := fun r => (r.2.resolve_left (fun g => g f)) (ok.mp zero)
    refine ⟨u,u,run,by rw [AbortRun,if_neg r],ready,?_,stack,delta⟩
    rw [result,reference,(outcome e.valid).2.2.2.2.1.mpr ⟨a,f,ok.mp zero⟩]
    exact m
  rw [if_neg zero] at ready
  have lack : ¬StreamQueue.Sufficient c.q.queue := fun k => zero (ok.mpr k)
  have eq : u.mem = (beforeAbort c p z).mem := by rw [beforeAbort,if_neg high,m]
  obtain ⟨v,sub,last,out,sp',change⟩ := issueAbort e check ⟨a,.inr lack⟩ ready stack eq delta
  refine ⟨u,v,run,sub,last,?_,sp',change⟩
  rw [out,beforeAbort,if_neg high,result,reference,(outcome e.valid).2.2.2.1.mpr ⟨a,f,lack⟩]
  rfl

theorem select (e : Boundary c p s) (check : CheckMem c p s z) (live : Live c p s z 8)
    (sp : z.regs.get? .x2 = some c.frame) :
    ∃ u, SegmentAt c z (selectPath c) u ∧ Finish c p s z u := by
  obtain ⟨x,front,l,m,stack,val⟩ := testOffset e live sp check
  unfold selectPath
  by_cases miss : selected c.q = 0
  · rw [if_pos miss]
    rw [if_pos (show word (selected c.q) = 0 by rw [miss];rfl)] at l
    exact ⟨x,front,stopped e check (fun a => a.1 miss) l m stack⟩
  rw [if_neg miss]
  rw [if_neg (wordNZ e.valid miss)] at l
  have transport {t : Machine} (eq : t.mem = z.mem) : CheckMem c p s t := by
    refine ⟨?_,by rw [sameRead p eq]; exact check.2⟩
    intro a ha; rw [eq]; exact check.1 a ha
  obtain ⟨y,body,g,mem,sp',st,req,ptr⟩ := testFlags e l stack val (transport m) miss
  by_cases close : inactive c.q ≠ 0
  · rw [if_pos close]
    rw [if_pos close] at g
    exact ⟨y,Segment.append front body,stopped e check (fun a => close a.2) g (mem.trans m) sp'⟩
  rw [if_neg close]
  rw [if_neg close] at g
  have a : Active c.q := ⟨miss,Classical.byContradiction close⟩
  obtain ⟨u,last,h,markedMem,sp'',state,arg,bytes⟩ :=
    testLimit e g sp' st req ptr (transport (mem.trans m)) a
  exact ⟨u,Segment.append front (Segment.append body last),
    proceedActive e check a h (markedMem.trans (storeEq (mem.trans m) _ _ p)) sp'' state arg bytes⟩

end Libp2p.OnStreamWrite.RISCV64
