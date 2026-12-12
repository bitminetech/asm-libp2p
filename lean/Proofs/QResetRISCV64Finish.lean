import Proofs.QResetRISCV64Branch
import Proofs.QResetRISCV64ReturnMemory

noncomputable section
namespace Libp2p.QReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x2 read_x5 write_x5 write_x1)
open VarintLength.RISCV64 (patchWord applyPeerWrites put_peers address_offset)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 8500000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

private theorem read_x6 (s : Machine) (word : Address) (known : s.regs.get? .x6 = some word) :
    (rX_bits (r 6)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 word known]

private theorem write_x6 (s : Machine) (word : Address) :
    (wX_bits (r 6) word).run s = .ok () (put s .x6 word) := rfl

private theorem at_stack {c : Call} {t : Machine} {i : Fin 21}
    (sp : t.regs.get? .x2 = some c.frameBase)
    {slot : Nat} {write : Bool}
    (event : (wrapperEvent c i).data = some (write, c.slot slot, 8))
    (access : (observed c i t).data = (t.regs.get? .x2).map
      (fun a => (write, a + BitVec.ofNat 64 slot, 8))) :
    observed c i t = wrapperEvent c i := by
  have data : (observed c i t).data = (wrapperEvent c i).data := by rw [access, sp, event]; rfl
  exact congrArg (fun d => (⟨sitePC c.base i, _, d⟩ : QEvent.RISCV64.Observation)) data

theorem Active.loadSlot {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 21}
    (b : Entry c p s) (a : Active c p s t i) (slot : Nat) (dst : regidx) (reg : Register)
    (castWord : Address → RegisterType reg) (imm : BitVec 12) (word : Address)
    (inst : (siteAt i).scalar = .LOAD (imm, r 2, dst, false, 8))
    (effective : c.frameBase + imm.signExtend 64 = c.slot slot)
    (range : slot + 8 ≤ 48) (aligned : slot % 8 = 0) (allowed : c.slotWord (c.slot slot))
    (actual : Snapshot p t (c.slot slot) = word)
    (write : ∀ u v, (wX_bits dst v).run u = .ok () (put u reg (castWord v)))
    (notNext : .nextPC ≠ reg) (notSP : .x2 ≠ reg) (volatileReg : volatile reg = true)
    (seen : (wrapperEvent c i).data = some (false, c.slot slot, 8))
    (access : (observed c i t).data = (t.regs.get? .x2).map
      (fun a => (false, a + BitVec.ofNat 64 slot, 8)))
    (next : sequential 0 i = sitePC 0 j) :
    let u := advanceRegister c.base i t reg (castWord word)
    ClosedStep c p i t u ∧ Active c p s u j :=
  a.load b (r 2) dst reg castWord imm c.frameBase (c.slot slot) word inst
    (fun u regs => read_x2 u _ (by rw [regs, prepare_read (by decide)]; exact a.stack))
    (.inl allowed) effective (aligned_offset _ slot (frame_aligned b.stackAligned b.stackFits) aligned)
    actual ⟨c.frame, by simp [Call.regions], slotSpan b.frameValid slot range⟩
    write notNext notSP volatileReg (at_stack a.stack seen access) next

theorem success_steps {c : Call} {p : Mapping} {s t : Machine} (b : Entry c p s)
    (a : Active c p s t 13) (value : t.regs.get? .x10 = some (status c.request))
    (mem : t.mem = (reserved c p s).mem) (fits : c.request.fits) :
    ∃ u, Prefix c p [13,14,15,16,17] t u ∧ Active c p s u 18 ∧
      u.regs.get? .x10 = some (status c.request) ∧ u.mem = (result c p s).mem := by
  let offset := BitVec.ofNat 64 (reservation c.request).offset
  let addr := c.queue (reservation c.request).offset
  let target := c.queue ((reservation c.request).offset + 16)
  let t1 := advanceRegister c.base 13 t .x5 c.events
  obtain ⟨ran13, a14⟩ := a.loadSlot b 24 (r 5) .x5 id 24 c.events rfl rfl
    (by decide) (by decide) ⟨3, rfl⟩ ((Snapshot.congr mem).trans (saved_queue b))
    write_x5 (by decide) (by decide) rfl rfl rfl (j := 14) rfl
  let t2 := advanceRegister c.base 14 t1 .x6 offset
  obtain ⟨ran14, a15⟩ := a14.loadSlot b 16 (r 6) .x6 id 16 offset rfl rfl
    (by decide) (by decide) ⟨2, rfl⟩ ((Snapshot.congr mem).trans (reserved_offset b fits))
    write_x6 (by decide) (by decide) rfl rfl rfl (j := 15) rfl
  have known5 : t2.regs.get? .x5 = some c.events :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide))
  have known6 : t2.regs.get? .x6 = some offset := advance_known _ _ _ _ _ (by decide)
  let t3 := advanceRegister c.base 15 t2 .x5 addr
  have ran15 := b.closeRegister a15.stable a15.loaded 15 a15.pc .x5 addr rfl
    (fun _ regs _ ready => by
      apply ready.write_register .x5 addr (by decide)
      exact ShellSize.RISCV64.execute_add _ (r 5) (r 6) (r 5) c.events offset _
        (read_x5 _ _ (by rw [prepare_read (by decide), regs]; exact known5))
        (read_x6 _ _ (by rw [prepare_read (by decide), regs]; exact known6))
        (write_x5 _ addr))
  have a16 := a15.register .x5 addr rfl (by decide) (j := 16) rfl
  let t4 := advanceRegister c.base 16 t3 .x6 c.request.stream
  obtain ⟨ran16, a17⟩ := a16.loadSlot b 32 (r 6) .x6 id 32 c.request.stream rfl rfl
    (by decide) (by decide) ⟨4, rfl⟩ ((Snapshot.congr mem).trans (saved_stream b))
    write_x6 (by decide) (by decide) rfl rfl rfl (j := 17) rfl
  have addrReg : t4.regs.get? .x5 = some addr :=
    (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_known _ _ _ _ _ (by decide))
  have strReg : t4.regs.get? .x6 = some c.request.stream := advance_known _ _ _ _ _ (by decide)
  have writeSafe : c.writable target := .inr ⟨fits, .inr ⟨2, rfl⟩⟩
  have effective : addr + (16#12).signExtend 64 = target := address_offset _ _ _
  have aligned : target.toNat % 8 = 0 := by
    apply aligned_offset _ _ b.stateAligned
    have room := (reservation c.request).bounds (reservation_layout _ b.layout)
      ((reservation_fits _ b.layout).2 fits)
    have countAligned := b.layout.2.2
    change (QRoom.headerBytes + c.request.header.count.toNat + 16) % 8 = 0
    unfold QRoom.headerBytes
    omega
  have data : observed c 17 t4 = wrapperEvent c 17 := by
    change (⟨_, _, (t4.regs.get? .x5).map (fun v => (true, v + 16#64, 8))⟩ : QEvent.RISCV64.Observation) =
      ⟨_, _, some (true, target, 8)⟩
    rw [addrReg]
    exact congrArg (fun a => (⟨sitePC c.base 17, _, some (true, a, 8)⟩ : QEvent.RISCV64.Observation)) effective
  let u := storeAdvanced p c.base 17 t4 target c.request.stream
  have readSrc m (regs : m.regs = (prepare c.base 17 t4).regs) :
      (rX_bits (r 6)).run m = .ok c.request.stream m :=
    read_x6 _ _ (by rw [regs, prepare_read (by decide)]; exact strReg)
  have readDst m (regs : m.regs = (prepare c.base 17 t4).regs) :
      (rX_bits (r 5)).run m = .ok addr m :=
    read_x5 _ _ (by rw [regs, prepare_read (by decide)]; exact addrReg)
  have ran17 := b.closeStore a17.stable a17.loaded 17 a17.pc (r 6) (r 5) 16 c.request.stream addr target
    writeSafe rfl readSrc readDst effective aligned data
  obtain ⟨_, st, code⟩ := b.store a17.stable a17.loaded 17 a17.pc (r 6) (r 5) 16 c.request.stream addr target
    rfl (readSrc _ rfl) (readDst _ rfl) effective writeSafe aligned
  have atPC : u.regs.get? .PC = some (sitePC c.base 18) :=
    (read_put _ _ _).trans (congrArg some (pc_next _ 17 18 rfl))
  have stableReg := store_other p c.base 17 t4 target c.request.stream
  have oldValue : t4.regs.get? .x10 = some (status c.request) := by
    change (advanceRegister c.base 16 t3 .x6 c.request.stream).regs.get? .x10 = _
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (advanceRegister c.base 15 t2 .x5 addr).regs.get? .x10 = _
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (advanceRegister c.base 14 t1 .x6 offset).regs.get? .x10 = _
    rw [advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans value
  exact ⟨u, .cons ran13 (.cons ran14 (.cons ran15 (.cons ran16 (.cons ran17 (.nil _))))),
    ⟨st, code, atPC, (stableReg .x2 (by decide) (by decide)).trans a17.stack⟩,
    (stableReg .x10 (by decide) (by decide)).trans oldValue, complete b mem fits⟩

end Libp2p.QReset.RISCV64
