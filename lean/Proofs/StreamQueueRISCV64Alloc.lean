import Proofs.StreamQueueRISCV64Start
import Proofs.StreamQueueRISCV64Entry
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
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

theorem first (e : Boundary c p s) (nz : c.q.count ≠ 0) :
    ∃ t, Segment c.base c.caller s (firstTrace c) t ∧ ToAlloc c p s t := by
  obtain ⟨m4,seg,beg⟩ := start e
  rw [if_neg nz] at beg
  obtain ⟨l4,sp,x,y,z,mem⟩ := beg
  have mem5 : (storeWord p m4 c.frame c.state).mem =
      (storeWord p (saved c p s) c.frame c.state).mem := storeEq mem
  have f5 := (((savedFrame e).trans (stackFrame (v:=c.state) e (.inl rfl) _)).change mem5)
  have p4 : m4.regs.get? .x2 = some (c.frame) := sp
  have ok4 : c.writable (c.frame) := .inl (.inl rfl)
  let m5 := storeAdvanced p c.base 4 m4 (c.frame) (c.state)
  obtain ⟨h4,st5⟩ := l4.store (ptr:=c.frame) (a:=c.frame) (word:=c.state) e
    (.Regidx 10) (.Regidx 2) 0 rfl ok4 (e.access _ (.inr ok4)).1 (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans p4)) (reg10 _ _ ((prepare_read (by decide)).trans x))
  have l5 : Live c p s m5 5 :=
    ⟨st5,f5.loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 4 5 rfl))⟩
  have r4 : Recorded c (event c.base 4 (some (c.frame,8))) m4 m5 := by
    apply h4.recorded
    change event c.base 4 ((m4.regs.get? .x2).map (fun x => (x + (0#64),8))) = _
    rw [p4]; simp only [Option.map_some,BitVec.add_zero]
  have mem6 : (storeWord p m5 (c.frame+8) c.key).mem = (pair c p (saved c p s)).mem :=
    storeEq (t:=m5) mem5
  have key : m5.regs.get? .x11 = some c.key := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans y
  have p5 : m5.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m5,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,sp]
  have ok5 : c.writable (c.frame+8) := .inl (.inr (.inl rfl))
  let m6 := storeAdvanced p c.base 5 m5 (c.frame+8) (c.key)
  obtain ⟨h5,st6⟩ := l5.store (ptr:=c.frame) (a:=c.frame+8) (word:=c.key) e
    (.Regidx 11) (.Regidx 2) 8 rfl ok5 (e.access _ (.inr ok5)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p5)) (reg11 _ _ ((prepare_read (by decide)).trans key))
  have l6 : Live c p s m6 6 :=
    ⟨st6,((((savedFrame e).trans (stackFrame e (.inl rfl) _)).trans (stackFrame e (.inr (.inl rfl)) _)).change mem6).loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 5 6 rfl))⟩
  have r5 : Recorded c (event c.base 5 (some (c.frame+8,8))) m5 m6 := by
    apply h5.recorded
    change event c.base 5 ((m5.regs.get? .x2).map (fun x => (x + (8#64),8))) = _
    rw [p5]; rfl
  have mem7 : (storeWord p m6 (c.frame+16) c.src).mem = (spill c p (saved c p s)).mem :=
    storeEq (t:=m6) mem6
  have source : m6.regs.get? .x12 = some c.src := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ((store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans z)
  have p6 : m6.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m6,m5,advance_other,store_other,advance_known,jumped_read,redirected,proceeded,sp]
  have ok6 : c.writable (c.frame+16) := .inl (.inr (.inr (.inl rfl)))
  let m7 := storeAdvanced p c.base 6 m6 (c.frame+16) (c.src)
  obtain ⟨h6,st7⟩ := l6.store (ptr:=c.frame) (a:=c.frame+16) (word:=c.src) e
    (.Regidx 12) (.Regidx 2) 16 rfl ok6 (e.access _ (.inr ok6)).1 rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p6)) (reg12 _ _ ((prepare_read (by decide)).trans source))
  have l7 : Live c p s m7 7 :=
    ⟨st7,((spillFrame e).change mem7).loaded e (fun _ h => .inl h),(read_put _ _ _).trans (congrArg some (pc_next c.base 6 7 rfl))⟩
  have r6 : Recorded c (event c.base 6 (some (c.frame+16,8))) m6 m7 := by
    apply h6.recorded
    change event c.base 6 ((m6.regs.get? .x2).map (fun x => (x + (16#64),8))) = _
    rw [p6]; rfl
  have next : sequentialTarget c.base 7 = c.alloc.caller := by
    change c.base + 28#64 + 4#64 = c.base + 32#64
    rw [BitVec.add_assoc];rfl
  have dest : sitePC c.base 7 + (-268#21).signExtend 64 = c.alloc.base := by
    change c.base + 28#64 + (-268#64) = c.base - 240#64
    bv_omega
  let final := jumped c.base 7 m7 c.alloc.caller c.alloc.base
  obtain ⟨h7,st,pc,lr⟩ := l7.call e (-268) _ _ rfl next dest (e.alloc nz).even
  have r7 : Recorded c (event c.base 7) m7 final := h7.recorded rfl
  have run : Segment c.base c.caller m4 (saveTrace c) final :=
    r4 (r5 (r6 (r7 (.done _))))
  refine ⟨final,seg.append run,st,pc,lr,?_,?_,?_,mem7⟩
  all_goals simp (disch := decide) only [final,m7,m6,m5,jumped_read,store_other,sp,x,y]


end Libp2p.StreamQueue.RISCV64
