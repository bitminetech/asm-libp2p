import Proofs.IdxDelRISCV64Traverse
import Proofs.IdxDelRISCV64Start
import Proofs.IdxDelRISCV64Length
noncomputable section
namespace Libp2p.IdxDel.RISCV64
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



def Final (c : Call) (p : Mapping) (s t : Machine) (v : Word) (m : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some v ∧ t.mem = m.mem

theorem success (e : Boundary c p s) {m : Machine} (l : Live c p s t 69) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t [event c.base 69,event c.base 70] u ∧ Final c p s u 0 m := by
  let x := advanceRegister c.base 69 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 69 t) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=70) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 69) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (lx.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 70 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 70 x) c.caller (sequentialTarget c.base 70)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 70) x (returns 70 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  refine ⟨_,edge (last (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)



theorem verified (e : Boundary c p s) :
    ∃ t, Run c s t ∧ Final c p s t 0 (result c p s) := by
  obtain ⟨v,first,iv,mv⟩ := start e
  have safe := Intact.start c p s
  obtain ⟨w,y,hashed,iw,mw⟩ := hashEntry e (by simp) iv (safe.transport mv) e.data.2.2.2.1
  obtain ⟨a,homeRun,ia,ma⟩ := foundHome e iw
  rw [mw,mv] at ma
  rw [← pos_zero e.valid] at ia
  obtain ⟨d,h,j,loop,id',md⟩ := eraseLoop e (xs:=c.q.entries) ia (safe.transport ma) ma
    (by simp) (fun _ hx => List.mem_cons_of_mem _ hx) e.data.2.2.2.2
  obtain ⟨u,last,post⟩ := success e (m:=result c p s) id'.live md
  exact ⟨u,(((first.append hashed).append homeRun).append loop).append last,post⟩

end Libp2p.IdxDel.RISCV64
