import Proofs.ScoreRejectedRISCV64Start
import Proofs.ScoreRejectedRISCV64Read
import Proofs.ScoreRejectedRISCV64Transfer
import Proofs.ScoreRejectedRISCV64Control
import Proofs.SeenDeliveredRISCV64Operations
import Proofs.ScoreRejectedRISCV64Restore
noncomputable section
namespace Libp2p.ScoreRejected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem test (e : Boundary c p s) {m : Machine} {n : Word}
    (h : Ready c p s t 9 m) (count : t.regs.get? .x14 = some n) :
    ∃ u, Recorded c (event c.base 9) t u ∧ Ready c p s u (if n = 0 then 22 else 10) m ∧
      u.regs.get? .x12 = t.regs.get? .x12 ∧ u.regs.get? .x14 = some n ∧ controls u = controls t := by
  let u := go c.base 9 22 t (n = 0)
  obtain ⟨edge,l⟩ := h.live.choose (j:=22) (k:=10) e rfl (n = 0) (branch9 e h.live count)
  refine ⟨u,edge.recorded rfl,⟨l,?_,(go_mem _ _ _ _ _).trans h.mem⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [u,controls,go_other,h.sp,count]

theorem peer (e : Boundary c p s) (l : Live c p s t 10) {a v : Word}
    (addr : t.regs.get? .x12 = some a) (value : half p t a = v)
    (ok : c.readable a 2) (align : a.toNat % 2 = 0) :
    let u := advanceRegister c.base 10 t .x15 v
    Recorded c (event c.base 10 (some (a,2))) t u ∧ Live c p s u 11 := by
  let m := prepared c.base 10 t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,translation⟩ := e.dataProfile _ prep
  have read := SeenDelivered.RISCV64.half_vmem_from_RAM (.Regidx 12) status mode ms mprv user translation
    (e.read _ prep a 2 ok).ordinary align (reg12 m a ((prepare_read (by decide)).trans addr))
    (BitVec.add_zero _) (e.readUnmasked _ prep a 2 ok)
  have ex := ShellAddress.RISCV64.executeUnsignedLoad m _ 0 (.Regidx 12) (.Regidx 15) 2
    (Or.inl rfl) _ read (put15 _ _)
  change (executeScalar (siteAt 10).scalar).run m = .ok (.Retire_Success ()) (put m .x15 (half p t a)) at ex
  rw [value] at ex
  obtain ⟨edge,live⟩ := l.writeReg (j:=11) e .x15 v rfl (by decide) rfl ex
  refine ⟨edge.recorded ?_,live⟩
  change event c.base 10 ((t.regs.get? .x12).map (fun y => (y + 0#64,2))) = _
  rw [addr]; simp

theorem done (e : Boundary c p s) {m : Machine} (h : Ready c p s t 9 m)
    (count : t.regs.get? .x14 = some 0) (saved : Saved c p s m) :
    ∃ u, Segment c.base c.caller t (epilogue c) u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.caller ∧ u.regs.get? .x2 = some c.stack ∧
      u.regs.get? .x1 = some c.caller ∧ u.regs.get? .x10 = some 0#64 ∧ u.mem = m.mem ∧ controls u = controls t := by
  obtain ⟨v,r,hv,_,_,f⟩ := test e h count
  have ready : Ready c p s v 22 m := hv
  obtain ⟨u,run,st,pc,sp,ra,z,mem,ctl⟩ := restore e ready (pop0 e (Delta.same saved ready.mem))
  exact ⟨u,r run,st,pc,sp,ra,z,mem.trans ready.mem,ctl.trans f⟩

end Libp2p.ScoreRejected.RISCV64
