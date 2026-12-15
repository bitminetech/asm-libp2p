import Proofs.ObservedRISCV64
import Proofs.HeapFreeRISCV64Memory
import Proofs.ShellRoomRISCV64Steps
import Proofs.OnTopicParamsRISCV64Control
noncomputable section
namespace Libp2p.OnTopicParams.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



def Final (c : Call) (p : Mapping) (s t : Machine) (v : Word) (m : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some v ∧ t.mem = m.mem

theorem storeEq {m : Machine} (h : t.mem = m.mem) (a v : Word) (p : Mapping) :
    (storeWord p t a v).mem = (storeWord p m a v).mem :=
  VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h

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


structure Cursor (c : Call) (p : Mapping) (s t : Machine) (i : Nat) (atSite : Fin 38) : Prop where
  live : Live c p s t atSite
  mem : t.mem = s.mem
  ptr : t.regs.get? .x13 = some (c.row i)
  len : t.regs.get? .x14 = some (word c.q.entries.length)
  src : t.regs.get? .x16 = some (c.key+8)
  out : t.regs.get? .x12 = some c.out
  idx : t.regs.get? .x17 = some (word i)

structure Copy (c : Call) (p : Mapping) (s t : Machine) (i j : Nat) (atSite : Fin 38) : Prop where
  live : Live c p s t atSite
  ptr : t.regs.get? .x13 = some (c.row i+16)
  src : t.regs.get? .x16 = some c.key
  out : t.regs.get? .x12 = some c.out
  idx : t.regs.get? .x17 = some (word i)
  off : t.regs.get? .x5 = some (displacement j)
  len : t.regs.get? .x6 = some 440
  frozen : SameOn p s t c.arg

structure Output (c : Call) (p : Mapping) (s t : Machine) (v : Word) : Prop where
  live : Live c p s t 35
  out : t.regs.get? .x12 = some c.out
  idx : t.regs.get? .x17 = some v

theorem sameRead (p : Mapping) (eq : t.mem = u.mem) : loadWord p t = loadWord p u :=
  HeapFree.RISCV64.sameRead p eq

theorem keyRead (e : Boundary c p s) (f : SameOn p s t c.arg) {j : Nat} (hj : j < 55) :
    mappedBytes (p.view t) (c.key+displacement j) 8 = keyWord c.q j := by
  refine Eq.trans ?_ (e.fields j hj)
  apply mapped_equal
  intro k hk
  apply f
  simpa only [address,word,displacement,BitVec.ofNat_add,BitVec.add_assoc] using
    region_contains_offset _ e.argValid (j*8+k) (by change j*8+k < 440; omega)

end Libp2p.OnTopicParams.RISCV64
