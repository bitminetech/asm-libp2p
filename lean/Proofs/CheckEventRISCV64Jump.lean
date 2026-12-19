import Proofs.CheckEventRISCV64Ready
import Proofs.CheckEventAddress

noncomputable section
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open VarintLength.RISCV64 (patchWord)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {x : Machine}

open MplexHeader.RISCV64 (execute_call)
open IdxFind.RISCV64 (reg10 put10)
def addressPC (b : Address) := b+1152
def enterAddress (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 283 s) .nextPC (addressPC base)) .x1
    (sequentialTarget base 283)) .PC (addressPC base)

theorem transferAddress (e : Boundary c p s) (l : Live c p s t 283) :
    Edge c 283 t (enterAddress c.base t) ∧ Stable p s (enterAddress c.base t) := by
  have prep : Stable p s (prepared c.base 283 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 283 t).regs.get? .PC = some (sitePC c.base 283) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 283 + (20#21).signExtend 64 = addressPC c.base := by
    change c.base + 1132#64 + (20#21).signExtend 64 = c.base +1152
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 283 + (20#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    exact VarintLength.RISCV64.aligned_offset _ e.even 1152 (by decide)
  have ex := execute_call (prepared c.base 283 t) (sitePC c.base 283) (sequentialTarget c.base 283)
    (20#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkAddress (b : Address) : sequentialTarget b 283 = b+1136 := by
  change b + 1132#64 + 4#64 = b + 1136#64
  rw [BitVec.add_assoc]; rfl

theorem enterAddress_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterAddress b s).regs.get? r = s.regs.get? r := by
  rw [enterAddress,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

structure Sent (c : Call) (p : Mapping) (s x t : Machine) : Prop where
  stable : Stable p s t
  pc : t.regs.get? .PC = some c.addr
  ptr : t.regs.get? .x10 = some (c.a.input+24)
  sp : t.regs.get? .x2 = some c.frame
  link : t.regs.get? .x1 = some c.resume
  same : Same c p s t
  mem : t.mem = x.mem

theorem delegate (e : Boundary c p s) (h : AtGate c p s x t .address) :
    ∃ u, Segment c.base c.caller t (delegateEvents c) u ∧ Sent c p s x u := by

  have arg : t.regs.get? .x10 = some c.a.input := h.values
  have l : Live c p s t 282 := ⟨h.fixed.stable,h.fixed.loaded,h.pc⟩
  have ex := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 282 t) _ (.Regidx 10) (.Regidx 10) .ADDI c.a.input 24
    (reg10 _ _ ((prepare_read (by decide)).trans arg)) (put10 _ _)
  let m := advanceRegister c.base 282 t .x10 (c.a.input+24)
  obtain ⟨a,l'⟩ := l.writeReg (j:=283) e .x10 (c.a.input+24) rfl (by decide) rfl ex
  have ra : Recorded c (event c.base 282) t m := a.recorded rfl
  obtain ⟨d,stable⟩ := transferAddress e l'
  let u := enterAddress c.base m
  have rd : Recorded c (event c.base 283) m u := d.recorded rfl
  refine ⟨u,ra (rd (.done _)),stable,read_put _ _ _,?_,?_,?_,h.fixed.same,h.fixed.memory⟩
  · simp (disch := decide) only [u,m,enterAddress_other,advance_known]
  · simp (disch := decide) only [u,m,enterAddress_other,advance_other,h.fixed.stack]
  · simp (disch := decide) only [u,enterAddress,read_put_other,read_put,linkAddress,Call.resume]

end Libp2p.CheckEvent.RISCV64
