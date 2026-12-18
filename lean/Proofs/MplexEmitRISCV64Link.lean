import Proofs.MplexEmitRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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

theorem reg8 (t : Machine) (value : Address) (known : t.regs.get? .x8 = some value) :
    (rX_bits (.Regidx 8)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x8 value known]

theorem put8 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 8) value).run t = .ok () (put t .x8 value) := rfl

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

theorem reg23 (t : Machine) (value : Address) (known : t.regs.get? .x23 = some value) :
    (rX_bits (.Regidx 23)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x23 value known]

theorem put23 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 23) value).run t = .ok () (put t .x23 value) := rfl

theorem reg24 (t : Machine) (value : Address) (known : t.regs.get? .x24 = some value) :
    (rX_bits (.Regidx 24)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x24 value known]

theorem put24 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 24) value).run t = .ok () (put t .x24 value) := rfl

theorem reg25 (t : Machine) (value : Address) (known : t.regs.get? .x25 = some value) :
    (rX_bits (.Regidx 25)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x25 value known]

theorem put25 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 25) value).run t = .ok () (put t .x25 value) := rfl

theorem reg26 (t : Machine) (value : Address) (known : t.regs.get? .x26 = some value) :
    (rX_bits (.Regidx 26)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x26 value known]

theorem put26 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 26) value).run t = .ok () (put t .x26 value) := rfl

theorem reg27 (t : Machine) (value : Address) (known : t.regs.get? .x27 = some value) :
    (rX_bits (.Regidx 27)).run t = .ok value t := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x27 value known]

theorem put27 (t : Machine) (value : Address) :
    (wX_bits (.Regidx 27) value).run t = .ok () (put t .x27 value) := rfl

def enterD95 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 95 s) .nextPC (mplex_headerBase base)) .x1
    (sequentialTarget base 95)) .PC (mplex_headerBase base)

theorem transferD95 (e : Boundary c p s) (l : Live c p s t 95) :
    InstructionEdge c 95 t (enterD95 c.base t) ∧ Stable p s (enterD95 c.base t) := by
  have prep : Stable p s (prepared c.base 95 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 95 t).regs.get? .PC = some (sitePC c.base 95) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 95 + (2095204#21).signExtend 64 = mplex_headerBase c.base := by
    change c.base + 380#64 + (2095204#21).signExtend 64 = c.base-1568
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 95 + (2095204#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (mplex_headerBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold mplex_headerBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 95 t) (sitePC c.base 95) (sequentialTarget c.base 95)
    (2095204#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD95 (b : Address) : sequentialTarget b 95 = b+384 := by
  change b + 380#64 + 4#64 = b + 384#64
  rw [BitVec.add_assoc]; rfl

theorem enterD95_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD95 b s).regs.get? r = s.regs.get? r := by
  rw [enterD95,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD143 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 143 s) .nextPC (chunk_takeBase base)) .x1
    (sequentialTarget base 143)) .PC (chunk_takeBase base)

theorem transferD143 (e : Boundary c p s) (l : Live c p s t 143) :
    InstructionEdge c 143 t (enterD143 c.base t) ∧ Stable p s (enterD143 c.base t) := by
  have prep : Stable p s (prepared c.base 143 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 143 t).regs.get? .PC = some (sitePC c.base 143) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 143 + (2095044#21).signExtend 64 = chunk_takeBase c.base := by
    change c.base + 572#64 + (2095044#21).signExtend 64 = c.base-1536
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 143 + (2095044#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (chunk_takeBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold chunk_takeBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 143 t) (sitePC c.base 143) (sequentialTarget c.base 143)
    (2095044#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD143 (b : Address) : sequentialTarget b 143 = b+576 := by
  change b + 572#64 + 4#64 = b + 576#64
  rw [BitVec.add_assoc]; rfl

theorem enterD143_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD143 b s).regs.get? r = s.regs.get? r := by
  rw [enterD143,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.MplexEmit.RISCV64
