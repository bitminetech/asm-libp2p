import Proofs.HeapFreeRISCV64Begin0
import Proofs.HeapFreeRISCV64Begin1
import Proofs.HeapFreeRISCV64Setup
import Proofs.HeapFreeRISCV64Walk
noncomputable section
namespace Libp2p.HeapFree.RISCV64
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



theorem release (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (beginFree c ++ (match c.q.block with
      | none => []
      | some k => prepare c k ++ walk c (chain c.q k))) u ∧ Live c p s u 52 ∧
      u.mem = (result c p s).mem := by
  have live : Live c p s s 0 := ⟨Stable.refl _ _,e.image,by
    change _ = some (c.base+0#64)
    rw [BitVec.add_zero]; exact e.pc⟩
  cases eq : c.q.block with
  | none =>
    have z : c.q.offset = 0#64 := by simp [Request.offset,eq]
    obtain ⟨t,first,h,mem,_⟩ := checkBegin1 e live e.inputPtr e.statePtr e.inputs.1 z
    refine ⟨t,by simpa using first,h,?_⟩
    rw [result,expected,reference,eq]
    exact mem
  | some k =>
    have nz : c.q.offset ≠ 0#64 := by
      rw [Request.offset,eq]
      exact offsetNonzero e.valid (e.valid.allocated _ eq).1
    obtain ⟨t,first,h,mem,base,off⟩ := checkBegin0 e live e.inputPtr e.statePtr e.inputs.1 nz
    rw [Request.offset,eq] at off
    obtain ⟨u,pre,lu,atU,mu⟩ := checkSetup e h eq mem base off
    have f := e.inputs.2
    rw [inputFields,eq] at f
    have l := e.valid.layout _ eq
    have fields := startFields e.valid (law e) l f.append.2 (word (c.q.used-k.size))
    rw [←sameRead p mu] at fields
    obtain ⟨v,run,ready,mv⟩ := checkWalk e lu atU (maximal _ _) l fields
    refine ⟨v,first.append (pre.append run),ready,?_⟩
    rw [mv,sameWrites p c.state mu,result,expected,reference,eq]
    rfl

theorem finish (e : Boundary c p s) (l52 : Live c p s t 52) :
    ∃ u, Segment c.base c.caller t (leave c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = t.mem := by
  let t53 := advanceRegister c.base 52 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 52 t) _ (.Regidx 0) (.Regidx 10)
    0#12 0#64 (by rfl) (put10 _ _)
  obtain ⟨h52,l53⟩ := l52.writeReg (j := 53) e .x10 0#64 rfl (by decide) rfl ex
  have edge52 : Recorded c (event c.base 52) t t53 := h52.recorded rfl
  have reg1at53 : t53.regs.get? .x1 = some c.caller := (l53.stable.registers _ rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 53 t53) := l53.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 53 t53) c.caller (sequentialTarget c.base 53)
    (by rw [prepare_read (by decide)]; exact reg1at53) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have edge53 : Recorded c (event c.base 53) t53 (returns c.base c.caller t53) :=
    Edge.recorded (l53.step e ret (read_put _ _ _)) rfl
  refine ⟨returns c.base c.caller t53,edge52 (edge53 (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,
    read_put _ _ _,?_,rfl⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)

end Libp2p.HeapFree.RISCV64
