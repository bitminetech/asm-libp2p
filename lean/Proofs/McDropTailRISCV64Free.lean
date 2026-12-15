import Proofs.McDropTailRISCV64Start
import Proofs.McDropTailRISCV64Entry
noncomputable section
namespace Libp2p.McDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem first (e : Boundary c p s) (nz : c.q.used ≠ 0) :
    ∃ t, Segment c.base c.caller s (firstTrace c) t ∧ ToFree c p s t := by
  obtain ⟨m6,seg,beg⟩ := start e
  rw [if_neg nz] at beg
  obtain ⟨l6,sp,x,y,mem⟩ := beg
  have mem7 : (storeWord p m6 c.frame c.state).mem =
      (storeWord p (saved c p s) c.frame c.state).mem := storeEq mem
  have f7 := (((savedFrame e).trans (stackFrame (v:=c.state) e (.inl rfl) _)).change mem7)
  have p6 : m6.regs.get? .x2 = some (c.frame) := sp
  have ok6 : c.writable (c.frame) := .inl (.inl rfl)
  let m7 := storeAdvanced p c.base 6 m6 (c.frame) (c.state)
  obtain ⟨h6,st7⟩ := l6.store (ptr:=c.frame) (a:=c.frame) (word:=c.state) e
    (.Regidx 10) (.Regidx 2) 0 rfl ok6 (e.access _ (.inr ok6)).1 (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans p6)) (reg10 _ _ ((prepare_read (by decide)).trans x))
  have l7 : Live c p s m7 7 :=
    ⟨st7,f7.loaded e (fun _ h => .inl (.inl h)),(read_put _ _ _).trans (congrArg some (pc_next c.base 6 7 rfl))⟩
  have r6 : Recorded c (event c.base 6 (some (c.frame,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun x => (x + (0#64),8))) = _
    rw [p6]; simp only [Option.map_some,BitVec.add_zero]
  have mem8 : (storeWord p m7 (c.frame+8) c.key).mem = (spill c p (saved c p s)).mem :=
    storeEq (t:=m7) mem7
  have key : m7.regs.get? .x11 = some c.key := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans y
  have p7 : m7.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m7,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,sp]
  have ok7 : c.writable (c.frame+8) := .inl (.inr (.inl rfl))
  let m8 := storeAdvanced p c.base 7 m7 (c.frame+8) (c.key)
  obtain ⟨h7,st8⟩ := l7.store (ptr:=c.frame) (a:=c.frame+8) (word:=c.key) e
    (.Regidx 11) (.Regidx 2) 8 rfl ok7 (e.access _ (.inr ok7)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p7)) (reg11 _ _ ((prepare_read (by decide)).trans key))
  have l8 : Live c p s m8 8 :=
    ⟨st8,((spillFrame e).change mem8).loaded e (fun _ h => .inl (.inl h)),(read_put _ _ _).trans (congrArg some (pc_next c.base 7 8 rfl))⟩
  have r7 : Recorded c (event c.base 7 (some (c.frame+8,8))) m7 m8 := by
    apply h7.recorded
    change event c.base 7 ((m7.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p7]; rfl
  have next : sequentialTarget c.base 8 = c.free.caller := by
    change c.base + 32#64 + 4#64 = c.base + 36#64
    rw [BitVec.add_assoc];rfl
  have dest : sitePC c.base 8 + (-37168#21).signExtend 64 = c.free.base := by
    change c.base + 32#64 + (-37168#64) = c.base - 37136#64
    bv_omega
  let final := jumped c.base 8 m8 c.free.caller c.free.base
  obtain ⟨h8,st,pc,lr⟩ := l8.call e (-37168) _ _ rfl next dest (e.free nz).even
  have r8 : Recorded c (event c.base 8) m8 final := h8.recorded rfl
  have run : Segment c.base c.caller m6
      [event c.base 6 (some (c.frame,8)),event c.base 7 (some (c.frame+8,8)),event c.base 8] final :=
    r6 (r7 (r8 (.done _)))
  refine ⟨final,seg.append run,st,pc,lr,?_,?_,?_,mem8⟩
  all_goals simp (disch := decide) only [final,m8,m7,jumped_read,store_other,sp,x,y]

def AfterFree (c : Call) (p : Mapping) (s t : Machine) :=
  Live c p s t 9 ∧ t.regs.get? .x2 = some c.frame ∧ t.mem = (released c p s).mem

theorem free (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : ToFree c p s t) :
    ∃ u, HeapFree.RISCV64.Run c.free t u ∧ AfterFree c p s u := by
  obtain ⟨u,run,st,pc,sp,_,_,mem⟩ := HeapFree.RISCV64.verified (freeEntry e nz h)
  obtain ⟨base,_,_,_,_,_,m⟩ := h
  have final : u.mem = (released c p s).mem := mem.trans (heapEq p c.state c.q.heap m)
  exact ⟨_,run,⟨base.trans (freeStable st),((releasedFrame e).change final).loaded e
    (fun _ x => .inl (beforePrior c _ x)),pc⟩,sp,final⟩

end Libp2p.McDropTail.RISCV64
