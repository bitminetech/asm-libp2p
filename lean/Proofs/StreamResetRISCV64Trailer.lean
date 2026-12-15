import Proofs.StreamResetTrailer
import Proofs.StreamResetRISCV64Finish
noncomputable section
namespace Libp2p.StreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 520000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem execute_ori (s after : Machine) (src dst : regidx) (imm : BitVec 12) (x : BitVec 64)
    (a : (rX_bits src).run s = .ok x s)
    (write : (wX_bits dst (x ||| sign_extend (m := 64) imm)).run s = .ok () after) :
    (execute_ITYPE imm src dst .ORI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_ITYPE, run_bind, a, write, run_pure, RETIRE_SUCCESS]

theorem keepLink (e : Boundary c p s) (t : Machine) (i : Nat) (a : i % 8 = 0) (lim : i ≤ 104) (x : Word) :
    loadWord p (storeWord p t (c.record + word i) x) c.frame = loadWord p t c.frame := by
  apply earlier e t (fieldWrite e i a lim) (fun _ h => frameByte e h)
  intro j hj k hk eq
  have inside := heapByte e (fieldSlot e.valid i a lim) hk
  rw [fieldAddr] at inside
  exact e.disjoint _ inside (eq ▸ frameByte e hj)

theorem trailer (e : Boundary c p s) (l : Live c p s t 18) (ptr : t.regs.get? .x12 = some c.record)
    (last : t.regs.get? .x5 = some (-1)) (stack : t.regs.get? .x2 = some c.frame)
    (ah : AtHead c.q c.state [] (loadWord p t)) :
    ∃ u, Segment c.base c.caller t (((exitPath c).drop 3).take 6) u ∧ Live c p s u 24 ∧
      u.regs.get? .x2 = some c.frame ∧ u.mem = (finishState (storeWord p) c.state c.q t).mem := by
  let t19 := storeAdvanced p c.base 18 t (c.record+96) (-1)
  obtain ⟨h18,l19⟩ := l.store (j:=19) (ptr:=c.record) (a:=c.record+96) (word:=-1) e
    (.Regidx 5) (.Regidx 12) 96 rfl (fieldWrite e 96 rfl (by decide)) (fieldAlign e 96 rfl) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans ptr)) (reg5 _ _ ((prepare_read (by decide)).trans last)) rfl
  have e18 : Recorded c (event c.base 18 (some (c.record+96,8))) t t19 := by
    apply h18.recorded
    change event c.base 18 ((t.regs.get? .x12).map (fun x => (x + 96#64,8))) = _
    rw [ptr]; rfl
  have a19 : t19.regs.get? .x12 = some c.record :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans ptr
  let t20 := storeAdvanced p c.base 19 t19 (c.record+104) 0
  obtain ⟨h19,l20⟩ := l19.store (j:=20) (ptr:=c.record) (a:=c.record+104) (word:=0) e
    (.Regidx 0) (.Regidx 12) 104 rfl (fieldWrite e 104 rfl (by decide)) (fieldAlign e 104 rfl) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans a19)) rfl rfl
  have e19 : Recorded c (event c.base 19 (some (c.record+104,8))) t19 t20 := by
    apply h19.recorded
    change event c.base 19 ((t19.regs.get? .x12).map (fun x => (x + 104#64,8))) = _
    rw [a19]; rfl
  have a20 : t20.regs.get? .x12 = some c.record :=
    (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans a19
  have rd : loadWord p t20 (c.record+24) = c.q.flags := flagRead (laws e) e.valid ah
  let t21 := advanceRegister c.base 20 t20 .x5 c.q.flags
  obtain ⟨h20,l21⟩ := l20.load (j:=21) (ptr:=c.record) (a:=c.record+24) (word:=c.q.flags) e
    (.Regidx 12) (.Regidx 5) 24 .x5 id rfl ⟨rfl,.inr (fieldWrite e 24 rfl (by decide))⟩
    (fieldAlign e 24 rfl) rfl (reg12 _ _ ((prepare_read (by decide)).trans a20)) rd put5 rfl (by decide) rfl
  have e20 : Recorded c (event c.base 20 (some (c.record+24,8))) t20 t21 := by
    apply h20.recorded
    change event c.base 20 ((t20.regs.get? .x12).map (fun x => (x + 24#64,8))) = _
    rw [a20]; rfl
  have f21 : t21.regs.get? .x5 = some c.q.flags := advance_known _ _ _ _ _ (by decide)
  let t22 := advanceRegister c.base 21 t21 .x5 (c.q.flags ||| 32)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x5 (c.q.flags ||| 32) rfl (by decide) rfl
    (execute_ori (prepared c.base 21 t21) _ (.Regidx 5) (.Regidx 5) 32 c.q.flags
      (reg5 _ _ ((prepare_read (by decide)).trans f21)) (put5 _ _))
  have f22 : t22.regs.get? .x5 = some (c.q.flags ||| 32) := advance_known _ _ _ _ _ (by decide)
  let t23 := advanceRegister c.base 22 t22 .x5 (resetFlags c.q.flags)
  obtain ⟨h22,l23⟩ := l22.writeReg (j:=23) e .x5 (resetFlags c.q.flags) rfl (by decide) rfl
    (ShellSize.RISCV64.execute_andi (prepared c.base 22 t22) _ (.Regidx 5) (.Regidx 5) (-129) (c.q.flags ||| 32)
      (reg5 _ _ ((prepare_read (by decide)).trans f22)) (put5 _ _))
  have e21 : Recorded c (event c.base 21) t21 t22 := h21.recorded rfl
  have e22 : Recorded c (event c.base 22) t22 t23 := h22.recorded rfl
  have f23 : t23.regs.get? .x5 = some (resetFlags c.q.flags) := advance_known _ _ _ _ _ (by decide)
  have a23 : t23.regs.get? .x12 = some c.record := by
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact a20
  let t24 := storeAdvanced p c.base 23 t23 (c.record+24) (resetFlags c.q.flags)
  obtain ⟨h23,l24⟩ := l23.store (j:=24) (ptr:=c.record) (a:=c.record+24) (word:=resetFlags c.q.flags) e
    (.Regidx 5) (.Regidx 12) 24 rfl (fieldWrite e 24 rfl (by decide)) (fieldAlign e 24 rfl) rfl
    (reg12 _ _ ((prepare_read (by decide)).trans a23)) (reg5 _ _ ((prepare_read (by decide)).trans f23)) rfl
  have e23 : Recorded c (event c.base 23 (some (c.record+24,8))) t23 t24 := by
    apply h23.recorded
    change event c.base 23 ((t23.regs.get? .x12).map (fun x => (x + 24#64,8))) = _
    rw [a23]; rfl
  refine ⟨t24,e18 (e19 (e20 (e21 (e22 (e23 (.done _)))))),l24,?_,rfl⟩
  rw [store_other _ _ _ _ _ _ _ (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide),
      store_other _ _ _ _ _ _ _ (by decide) (by decide)]
  exact stack

theorem finishCongr (p : Mapping) (a : Word) (q : Request) (h : t.mem = u.mem) :
    (finishState (storeWord p) a q t).mem = (finishState (storeWord p) a q u).mem := by
  cases t; cases u; dsimp at h; subst_vars; rfl

end Libp2p.StreamReset.RISCV64
