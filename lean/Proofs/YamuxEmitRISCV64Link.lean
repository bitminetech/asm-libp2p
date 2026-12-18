import Proofs.YamuxEmitRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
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

def enterD47 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 47 s) .nextPC (yamux_headerBase base)) .x1
    (sequentialTarget base 47)) .PC (yamux_headerBase base)

theorem transferD47 (e : Boundary c p s) (l : Live c p s t 47) :
    InstructionEdge c 47 t (enterD47 c.base t) ∧ Stable p s (enterD47 c.base t) := by
  have prep : Stable p s (prepared c.base 47 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 47 t).regs.get? .PC = some (sitePC c.base 47) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 47 + (2096660#21).signExtend 64 = yamux_headerBase c.base := by
    change c.base + 188#64 + (2096660#21).signExtend 64 = c.base-304
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 47 + (2096660#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (yamux_headerBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold yamux_headerBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 47 t) (sitePC c.base 47) (sequentialTarget c.base 47)
    (2096660#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD47 (b : Address) : sequentialTarget b 47 = b+192 := by
  change b + 188#64 + 4#64 = b + 192#64
  rw [BitVec.add_assoc]; rfl

theorem enterD47_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD47 b s).regs.get? r = s.regs.get? r := by
  rw [enterD47,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD101 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 101 s) .nextPC (yamux_headerBase base)) .x1
    (sequentialTarget base 101)) .PC (yamux_headerBase base)

theorem transferD101 (e : Boundary c p s) (l : Live c p s t 101) :
    InstructionEdge c 101 t (enterD101 c.base t) ∧ Stable p s (enterD101 c.base t) := by
  have prep : Stable p s (prepared c.base 101 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 101 t).regs.get? .PC = some (sitePC c.base 101) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 101 + (2096444#21).signExtend 64 = yamux_headerBase c.base := by
    change c.base + 404#64 + (2096444#21).signExtend 64 = c.base-304
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 101 + (2096444#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (yamux_headerBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold yamux_headerBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 101 t) (sitePC c.base 101) (sequentialTarget c.base 101)
    (2096444#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD101 (b : Address) : sequentialTarget b 101 = b+408 := by
  change b + 404#64 + 4#64 = b + 408#64
  rw [BitVec.add_assoc]; rfl

theorem enterD101_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD101 b s).regs.get? r = s.regs.get? r := by
  rw [enterD101,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD156 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 156 s) .nextPC (yamux_headerBase base)) .x1
    (sequentialTarget base 156)) .PC (yamux_headerBase base)

theorem transferD156 (e : Boundary c p s) (l : Live c p s t 156) :
    InstructionEdge c 156 t (enterD156 c.base t) ∧ Stable p s (enterD156 c.base t) := by
  have prep : Stable p s (prepared c.base 156 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 156 t).regs.get? .PC = some (sitePC c.base 156) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 156 + (2096224#21).signExtend 64 = yamux_headerBase c.base := by
    change c.base + 624#64 + (2096224#21).signExtend 64 = c.base-304
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 156 + (2096224#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (yamux_headerBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold yamux_headerBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 156 t) (sitePC c.base 156) (sequentialTarget c.base 156)
    (2096224#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD156 (b : Address) : sequentialTarget b 156 = b+628 := by
  change b + 624#64 + 4#64 = b + 628#64
  rw [BitVec.add_assoc]; rfl

theorem enterD156_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD156 b s).regs.get? r = s.regs.get? r := by
  rw [enterD156,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD213 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 213 s) .nextPC (chunk_takeBase base)) .x1
    (sequentialTarget base 213)) .PC (chunk_takeBase base)

theorem transferD213 (e : Boundary c p s) (l : Live c p s t 213) :
    InstructionEdge c 213 t (enterD213 c.base t) ∧ Stable p s (enterD213 c.base t) := by
  have prep : Stable p s (prepared c.base 213 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 213 t).regs.get? .PC = some (sitePC c.base 213) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 213 + (2096124#21).signExtend 64 = chunk_takeBase c.base := by
    change c.base + 852#64 + (2096124#21).signExtend 64 = c.base-176
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 213 + (2096124#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (chunk_takeBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold chunk_takeBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 213 t) (sitePC c.base 213) (sequentialTarget c.base 213)
    (2096124#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD213 (b : Address) : sequentialTarget b 213 = b+856 := by
  change b + 852#64 + 4#64 = b + 856#64
  rw [BitVec.add_assoc]; rfl

theorem enterD213_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD213 b s).regs.get? r = s.regs.get? r := by
  rw [enterD213,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD231 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 231 s) .nextPC (yamux_headerBase base)) .x1
    (sequentialTarget base 231)) .PC (yamux_headerBase base)

theorem transferD231 (e : Boundary c p s) (l : Live c p s t 231) :
    InstructionEdge c 231 t (enterD231 c.base t) ∧ Stable p s (enterD231 c.base t) := by
  have prep : Stable p s (prepared c.base 231 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 231 t).regs.get? .PC = some (sitePC c.base 231) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 231 + (2095924#21).signExtend 64 = yamux_headerBase c.base := by
    change c.base + 924#64 + (2095924#21).signExtend 64 = c.base-304
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 231 + (2095924#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (yamux_headerBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold yamux_headerBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 231 t) (sitePC c.base 231) (sequentialTarget c.base 231)
    (2095924#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD231 (b : Address) : sequentialTarget b 231 = b+928 := by
  change b + 924#64 + 4#64 = b + 928#64
  rw [BitVec.add_assoc]; rfl

theorem enterD231_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD231 b s).regs.get? r = s.regs.get? r := by
  rw [enterD231,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD285 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 285 s) .nextPC (yamux_headerBase base)) .x1
    (sequentialTarget base 285)) .PC (yamux_headerBase base)

theorem transferD285 (e : Boundary c p s) (l : Live c p s t 285) :
    InstructionEdge c 285 t (enterD285 c.base t) ∧ Stable p s (enterD285 c.base t) := by
  have prep : Stable p s (prepared c.base 285 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 285 t).regs.get? .PC = some (sitePC c.base 285) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 285 + (2095708#21).signExtend 64 = yamux_headerBase c.base := by
    change c.base + 1140#64 + (2095708#21).signExtend 64 = c.base-304
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 285 + (2095708#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (yamux_headerBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold yamux_headerBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 285 t) (sitePC c.base 285) (sequentialTarget c.base 285)
    (2095708#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD285 (b : Address) : sequentialTarget b 285 = b+1144 := by
  change b + 1140#64 + 4#64 = b + 1144#64
  rw [BitVec.add_assoc]; rfl

theorem enterD285_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD285 b s).regs.get? r = s.regs.get? r := by
  rw [enterD285,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.YamuxEmit.RISCV64
