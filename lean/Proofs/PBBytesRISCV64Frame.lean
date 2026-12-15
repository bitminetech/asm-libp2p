import Proofs.PBBytesSpan
import Proofs.PBBytesRISCV64Byte
import Proofs.PBBytesRISCV64Control
noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)

structure Held (c : Call) (p : Mapping) (s t : Machine) (i : Fin 38) (a d v : Word) : Prop where
  live : Live c p s t i
  request : t.regs.get? .x10 = some c.state
  src : t.regs.get? .x11 = some a
  dest : t.regs.get? .x12 = some c.dst
  output : t.regs.get? .x13 = some c.output
  cur : t.regs.get? .x14 = some d
  val : t.regs.get? .x15 = some v
  limit : t.regs.get? .x17 = some 128
  delta : Delta p c.owned s t

def Source (c : Call) (a : Word) := ∃ i < c.q.count, a = address c.src i

theorem sizeValue (e : Boundary c p s) (h : Delta p c.owned s t) :
    mappedBytes (p.view t) (c.state+8) 8 = c.q.value := by
  refine Eq.trans (mapped_equal 8 ?_) e.fields.2.1
  intro i hi
  apply Delta.outside e h (fun _ w => w)
  refine .inr (.inl ⟨8 + i,by omega,?_⟩)
  simp [address,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem emitEq (p : Mapping) (a : Address) (xs : List Byte) (eq : t.mem = u.mem) :
    (emit (writeByte p) a t xs).mem = (emit (writeByte p) a u xs).mem := by
  induction xs generalizing t u a with
  | nil => exact eq
  | cons x xs ih =>
    rw [emit,emit]
    exact ih _ (MsPut.RISCV64.byte_congr eq)

theorem success (e : Boundary c p s) {m : Machine} (l : Live c p s t 36) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t [event c.base 36,event c.base 37] u ∧ Final c p s u 0 m := by
  let x := advanceRegister c.base 36 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 36 t) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=37) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 36) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (lx.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 37 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 37 x) c.caller (sequentialTarget c.base 37)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 37) x (returns 37 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  refine ⟨_,edge (last (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)


end Libp2p.PBBytes.RISCV64
