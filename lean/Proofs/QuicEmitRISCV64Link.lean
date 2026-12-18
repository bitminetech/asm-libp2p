import Proofs.QuicEmitRISCV64Control
import Proofs.ObservedRISCV64

noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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

def enterD28 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 28 s) .nextPC (qresetBase base)) .x1
    (sequentialTarget base 28)) .PC (qresetBase base)

theorem transferD28 (e : Boundary c p s) (l : Live c p s t 28) :
    InstructionEdge c 28 t (enterD28 c.base t) ∧ Stable p s (enterD28 c.base t) := by
  have prep : Stable p s (prepared c.base 28 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 28 t).regs.get? .PC = some (sitePC c.base 28) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 28 + (2074512#21).signExtend 64 = qresetBase c.base := by
    change c.base + 112#64 + (2074512#21).signExtend 64 = c.base-22528
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 28 + (2074512#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (qresetBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold qresetBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 28 t) (sitePC c.base 28) (sequentialTarget c.base 28)
    (2074512#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD28 (b : Address) : sequentialTarget b 28 = b+116 := by
  change b + 112#64 + 4#64 = b + 116#64
  rw [BitVec.add_assoc]; rfl

theorem enterD28_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD28 b s).regs.get? r = s.regs.get? r := by
  rw [enterD28,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD42 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 42 s) .nextPC (qeventBase base)) .x1
    (sequentialTarget base 42)) .PC (qeventBase base)

theorem transferD42 (e : Boundary c p s) (l : Live c p s t 42) :
    InstructionEdge c 42 t (enterD42 c.base t) ∧ Stable p s (enterD42 c.base t) := by
  have prep : Stable p s (prepared c.base 42 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 42 t).regs.get? .PC = some (sitePC c.base 42) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 42 + (2074328#21).signExtend 64 = qeventBase c.base := by
    change c.base + 168#64 + (2074328#21).signExtend 64 = c.base-22656
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 42 + (2074328#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (qeventBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold qeventBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 42 t) (sitePC c.base 42) (sequentialTarget c.base 42)
    (2074328#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD42 (b : Address) : sequentialTarget b 42 = b+172 := by
  change b + 168#64 + 4#64 = b + 172#64
  rw [BitVec.add_assoc]; rfl

theorem enterD42_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD42 b s).regs.get? r = s.regs.get? r := by
  rw [enterD42,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD58 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 58 s) .nextPC (stream_handleBase base)) .x1
    (sequentialTarget base 58)) .PC (stream_handleBase base)

theorem transferD58 (e : Boundary c p s) (l : Live c p s t 58) :
    InstructionEdge c 58 t (enterD58 c.base t) ∧ Stable p s (enterD58 c.base t) := by
  have prep : Stable p s (prepared c.base 58 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 58 t).regs.get? .PC = some (sitePC c.base 58) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 58 + (2038520#21).signExtend 64 = stream_handleBase c.base := by
    change c.base + 232#64 + (2038520#21).signExtend 64 = c.base-58400
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 58 + (2038520#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (stream_handleBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold stream_handleBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 58 t) (sitePC c.base 58) (sequentialTarget c.base 58)
    (2038520#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD58 (b : Address) : sequentialTarget b 58 = b+236 := by
  change b + 232#64 + 4#64 = b + 236#64
  rw [BitVec.add_assoc]; rfl

theorem enterD58_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD58 b s).regs.get? r = s.regs.get? r := by
  rw [enterD58,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD83 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 83 s) .nextPC (qroomBase base)) .x1
    (sequentialTarget base 83)) .PC (qroomBase base)

theorem transferD83 (e : Boundary c p s) (l : Live c p s t 83) :
    InstructionEdge c 83 t (enterD83 c.base t) ∧ Stable p s (enterD83 c.base t) := by
  have prep : Stable p s (prepared c.base 83 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 83 t).regs.get? .PC = some (sitePC c.base 83) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 83 + (2074116#21).signExtend 64 = qroomBase c.base := by
    change c.base + 332#64 + (2074116#21).signExtend 64 = c.base-22704
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 83 + (2074116#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (qroomBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold qroomBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 83 t) (sitePC c.base 83) (sequentialTarget c.base 83)
    (2074116#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD83 (b : Address) : sequentialTarget b 83 = b+336 := by
  change b + 332#64 + 4#64 = b + 336#64
  rw [BitVec.add_assoc]; rfl

theorem enterD83_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD83 b s).regs.get? r = s.regs.get? r := by
  rw [enterD83,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD99 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 99 s) .nextPC (qeventBase base)) .x1
    (sequentialTarget base 99)) .PC (qeventBase base)

theorem transferD99 (e : Boundary c p s) (l : Live c p s t 99) :
    InstructionEdge c 99 t (enterD99 c.base t) ∧ Stable p s (enterD99 c.base t) := by
  have prep : Stable p s (prepared c.base 99 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 99 t).regs.get? .PC = some (sitePC c.base 99) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 99 + (2074100#21).signExtend 64 = qeventBase c.base := by
    change c.base + 396#64 + (2074100#21).signExtend 64 = c.base-22656
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 99 + (2074100#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (qeventBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold qeventBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 99 t) (sitePC c.base 99) (sequentialTarget c.base 99)
    (2074100#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD99 (b : Address) : sequentialTarget b 99 = b+400 := by
  change b + 396#64 + 4#64 = b + 400#64
  rw [BitVec.add_assoc]; rfl

theorem enterD99_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD99 b s).regs.get? r = s.regs.get? r := by
  rw [enterD99,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD124 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 124 s) .nextPC (chunk_takeBase base)) .x1
    (sequentialTarget base 124)) .PC (chunk_takeBase base)

theorem transferD124 (e : Boundary c p s) (l : Live c p s t 124) :
    InstructionEdge c 124 t (enterD124 c.base t) ∧ Stable p s (enterD124 c.base t) := by
  have prep : Stable p s (prepared c.base 124 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 124 t).regs.get? .PC = some (sitePC c.base 124) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 124 + (2045712#21).signExtend 64 = chunk_takeBase c.base := by
    change c.base + 496#64 + (2045712#21).signExtend 64 = c.base-50944
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 124 + (2045712#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (chunk_takeBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold chunk_takeBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 124 t) (sitePC c.base 124) (sequentialTarget c.base 124)
    (2045712#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD124 (b : Address) : sequentialTarget b 124 = b+500 := by
  change b + 496#64 + 4#64 = b + 500#64
  rw [BitVec.add_assoc]; rfl

theorem enterD124_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD124 b s).regs.get? r = s.regs.get? r := by
  rw [enterD124,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next

def enterD142 (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 142 s) .nextPC (qeventBase base)) .x1
    (sequentialTarget base 142)) .PC (qeventBase base)

theorem transferD142 (e : Boundary c p s) (l : Live c p s t 142) :
    InstructionEdge c 142 t (enterD142 c.base t) ∧ Stable p s (enterD142 c.base t) := by
  have prep : Stable p s (prepared c.base 142 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 142 t).regs.get? .PC = some (sitePC c.base 142) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 142 + (2073928#21).signExtend 64 = qeventBase c.base := by
    change c.base + 568#64 + (2073928#21).signExtend 64 = c.base-22656
    rw [BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have even : Sail.BitVec.access (sitePC c.base 142 + (2073928#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have aligned : (qeventBase c.base).toNat % 2 = 0 := by
      have := e.even
      unfold qeventBase
      bv_omega
    simpa using VarintLength.RISCV64.aligned_offset _ aligned 0 (by decide)
  have ex := execute_call (prepared c.base 142 t) (sitePC c.base 142) (sequentialTarget c.base 142)
    (2073928#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkD142 (b : Address) : sequentialTarget b 142 = b+572 := by
  change b + 568#64 + 4#64 = b + 572#64
  rw [BitVec.add_assoc]; rfl

theorem enterD142_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterD142 b s).regs.get? r = s.regs.get? r := by
  rw [enterD142,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next


end Libp2p.QuicEmit.RISCV64
