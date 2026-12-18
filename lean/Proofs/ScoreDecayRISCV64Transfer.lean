import Proofs.ScoreDecayRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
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


theorem reg9 (t : Machine) (value : Address) (known : t.regs.get? .x9 = some value) :
    (rX_bits (.Regidx 9)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x9 value known]

theorem put9 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 9) value).run t = .ok () (put t .x9 value) := rfl

theorem reg18 (t : Machine) (value : Address) (known : t.regs.get? .x18 = some value) :
    (rX_bits (.Regidx 18)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x18 value known]

theorem put18 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 18) value).run t = .ok () (put t .x18 value) := rfl

theorem reg19 (t : Machine) (value : Address) (known : t.regs.get? .x19 = some value) :
    (rX_bits (.Regidx 19)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x19 value known]

theorem put19 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 19) value).run t = .ok () (put t .x19 value) := rfl

theorem reg20 (t : Machine) (value : Address) (known : t.regs.get? .x20 = some value) :
    (rX_bits (.Regidx 20)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x20 value known]

theorem put20 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 20) value).run t = .ok () (put t .x20 value) := rfl

theorem reg21 (t : Machine) (value : Address) (known : t.regs.get? .x21 = some value) :
    (rX_bits (.Regidx 21)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x21 value known]

theorem put21 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 21) value).run t = .ok () (put t .x21 value) := rfl

theorem reg22 (t : Machine) (value : Address) (known : t.regs.get? .x22 = some value) :
    (rX_bits (.Regidx 22)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x22 value known]

theorem put22 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 22) value).run t = .ok () (put t .x22 value) := rfl

def enterD32 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 32 s) .nextPC (decayBase base)) .x1
    (sequentialTarget base 32)) .PC (decayBase base)

theorem transferD32 (e : Boundary c p s) (l : Live c p s t 32) :
    InstructionEdge c 32 t (enterD32 c.base t) ∧ Stable p s (enterD32 c.base t) := by
  have prep : Stable p s (prepared c.base 32 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 32 t).regs.get? .PC = some (sitePC c.base 32) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 32 + (2144#21).signExtend 64 = decayBase c.base := by
    change c.base + 128#64 + (2144#21).signExtend 64 = c.base+2272
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 32 + (2144#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.evenChild 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 32 t) (sitePC c.base 32) (sequentialTarget c.base 32)
    (2144#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD32 (b : Address) : sequentialTarget b 32 = b+132 := by
  change b + 128#64 + 4#64 = b + 132#64
  rw [BitVec.add_assoc]; rfl

theorem enterD32_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD32 b s).regs.get? r = s.regs.get? r := by
  rw [enterD32,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD36 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 36 s) .nextPC (decayBase base)) .x1
    (sequentialTarget base 36)) .PC (decayBase base)

theorem transferD36 (e : Boundary c p s) (l : Live c p s t 36) :
    InstructionEdge c 36 t (enterD36 c.base t) ∧ Stable p s (enterD36 c.base t) := by
  have prep : Stable p s (prepared c.base 36 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 36 t).regs.get? .PC = some (sitePC c.base 36) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 36 + (2128#21).signExtend 64 = decayBase c.base := by
    change c.base + 144#64 + (2128#21).signExtend 64 = c.base+2272
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 36 + (2128#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.evenChild 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 36 t) (sitePC c.base 36) (sequentialTarget c.base 36)
    (2128#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD36 (b : Address) : sequentialTarget b 36 = b+148 := by
  change b + 144#64 + 4#64 = b + 148#64
  rw [BitVec.add_assoc]; rfl

theorem enterD36_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD36 b s).regs.get? r = s.regs.get? r := by
  rw [enterD36,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD40 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 40 s) .nextPC (decayBase base)) .x1
    (sequentialTarget base 40)) .PC (decayBase base)

theorem transferD40 (e : Boundary c p s) (l : Live c p s t 40) :
    InstructionEdge c 40 t (enterD40 c.base t) ∧ Stable p s (enterD40 c.base t) := by
  have prep : Stable p s (prepared c.base 40 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 40 t).regs.get? .PC = some (sitePC c.base 40) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 40 + (2112#21).signExtend 64 = decayBase c.base := by
    change c.base + 160#64 + (2112#21).signExtend 64 = c.base+2272
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 40 + (2112#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.evenChild 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 40 t) (sitePC c.base 40) (sequentialTarget c.base 40)
    (2112#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD40 (b : Address) : sequentialTarget b 40 = b+164 := by
  change b + 160#64 + 4#64 = b + 164#64
  rw [BitVec.add_assoc]; rfl

theorem enterD40_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD40 b s).regs.get? r = s.regs.get? r := by
  rw [enterD40,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD44 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 44 s) .nextPC (decayBase base)) .x1
    (sequentialTarget base 44)) .PC (decayBase base)

theorem transferD44 (e : Boundary c p s) (l : Live c p s t 44) :
    InstructionEdge c 44 t (enterD44 c.base t) ∧ Stable p s (enterD44 c.base t) := by
  have prep : Stable p s (prepared c.base 44 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 44 t).regs.get? .PC = some (sitePC c.base 44) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 44 + (2096#21).signExtend 64 = decayBase c.base := by
    change c.base + 176#64 + (2096#21).signExtend 64 = c.base+2272
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 44 + (2096#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.evenChild 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 44 t) (sitePC c.base 44) (sequentialTarget c.base 44)
    (2096#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD44 (b : Address) : sequentialTarget b 44 = b+180 := by
  change b + 176#64 + 4#64 = b + 180#64
  rw [BitVec.add_assoc]; rfl

theorem enterD44_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD44 b s).regs.get? r = s.regs.get? r := by
  rw [enterD44,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD52 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 52 s) .nextPC (decayBase base)) .x1
    (sequentialTarget base 52)) .PC (decayBase base)

theorem transferD52 (e : Boundary c p s) (l : Live c p s t 52) :
    InstructionEdge c 52 t (enterD52 c.base t) ∧ Stable p s (enterD52 c.base t) := by
  have prep : Stable p s (prepared c.base 52 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 52 t).regs.get? .PC = some (sitePC c.base 52) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 52 + (2064#21).signExtend 64 = decayBase c.base := by
    change c.base + 208#64 + (2064#21).signExtend 64 = c.base+2272
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 52 + (2064#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.evenChild 0 (by decide)
    simpa using z
  have ex := execute_call (prepared c.base 52 t) (sitePC c.base 52) (sequentialTarget c.base 52)
    (2064#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD52 (b : Address) : sequentialTarget b 52 = b+212 := by
  change b + 208#64 + 4#64 = b + 212#64
  rw [BitVec.add_assoc]; rfl

theorem enterD52_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD52 b s).regs.get? r = s.regs.get? r := by
  rw [enterD52,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.ScoreDecay.RISCV64
