import Models.PeerScoreRISCV64Execution

noncomputable section
namespace Libp2p.PeerScore.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open LeanRV64D.CSRAccessType LeanRV64D.ExecutionResult
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (s : Machine) :
    ((a >>= k : SailM β).run s) =
      match a.run s with
      | .ok v s' => (k v).run s'
      | .error err s' => .error err s' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a s <;> rfl

theorem run_pure {α : Type} (v : α) (s : Machine) :
    (pure v : SailM α).run s = .ok v s := rfl

theorem readSome (s : Machine) (r : Register) (v : RegisterType r)
    (h : s.regs.get? r = some v) :
    (LeanRV64D.readReg r).run s = .ok v s := by
  unfold LeanRV64D.readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run s = .ok s s := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

theorem writeState (s : Machine) (r : Register) (v : RegisterType r) :
    (LeanRV64D.writeReg r v).run s = .ok () (put s r v) := rfl

theorem readUpdated (s : Machine) (r : Register) (v : RegisterType r) :
    (LeanRV64D.readReg r).run (put s r v) = .ok v (put s r v) := by
  apply readSome
  exact Discv5.RISCV64.LinuxRAM.read_put _ _ _

theorem getOther (s : Machine) (written read : Register) (value : RegisterType written)
    (different : read ≠ written) :
    (put s written value).regs.get? read = s.regs.get? read := by
  unfold put Discv5.RISCV64.LinuxRAM.put
  rw [Std.ExtDHashMap.get?_insert]
  simp [Ne.symm different]

def dirty (s : Machine) (status : Word) :=
  let fs := Sail.BitVec.updateSubrange status 14 13 3#2
  put (put s .mstatus fs) .mstatus (Sail.BitVec.updateSubrange fs 63 63 1#1)

theorem dirtyContext (stage2 : Machine) (status : Word)
    (atMstatus : stage2.regs.get? .mstatus = some status) :
    (dirty_fd_context ()).run stage2 = .ok () (dirty stage2 status) := by
  let fs := Sail.BitVec.updateSubrange status 14 13 3#2
  let stage3 := put stage2 .mstatus fs
  let sd := Sail.BitVec.updateSubrange fs 63 63 1#1
  let stage4 := put stage3 .mstatus sd
  have supported : hartSupports .Ext_F = true := by decide +kernel
  have callback : ∀ value : BitVec 64, long_csr_write_callback "mstatus" "mstatush" value = pure () := by
    intro value
    rfl
  unfold dirty_fd_context
  have allowed : (assert (hartSupports .Ext_F) "extensions/FD/fdext_regs.sail:111.28-111.29" :
      SailM Unit) = pure () := by
    rw [supported]
    rfl
  rw [run_bind, allowed, run_pure]
  dsimp only
  rw [run_bind, readSome stage2 .mstatus status atMstatus]
  dsimp only
  rw [run_bind, writeState]
  change (_ : SailM Unit).run stage3 = _
  rw [run_bind, readUpdated stage2 .mstatus fs]
  dsimp only
  rw [run_bind, writeState]
  change (_ : SailM Unit).run stage4 = _
  rw [run_bind, readUpdated stage3 .mstatus sd]
  simp [callback, stage4]
  rfl

def sticky (c : BitVec 32) (ff : BitVec 5) :=
  Sail.BitVec.updateSubrange c 4 0 (_get_Fcsr_FFLAGS c ||| ff)

def accrue (s : Machine) (c : BitVec 32) (status : Word) (ff : BitVec 5) :=
  let u := put s .fcsr (sticky c ff)
  if _get_Fcsr_FFLAGS c != (_get_Fcsr_FFLAGS c ||| ff) then dirty u status else u

theorem accrue_run (s : Machine) (c : BitVec 32) (status : Word)
    (sc : s.regs.get? .fcsr = some c) (ss : s.regs.get? .mstatus = some status) (ff : BitVec 5) :
    (accrue_fflags ff).run s = .ok () (accrue s c status ff) := by
  let u := put s .fcsr (sticky c ff)
  have us : u.regs.get? .mstatus = some status :=
    (getOther _ _ _ _ (by decide)).trans ss
  have dirtyRun : (dirty_fd_context_if_present ()).run u = .ok () (dirty u status) := by
    have supported : hartSupports .Ext_F = true := by decide +kernel
    have zfinx : hartSupports .Ext_Zfinx = false := by decide +kernel
    unfold dirty_fd_context_if_present
    rw [supported, zfinx]
    exact dirtyContext u status us
  have later : (dirty u status).regs.get? .fcsr = some (sticky c ff) := by
    simp only [dirty,u,getOther _ .mstatus .fcsr _ (by decide)]
    exact Discv5.RISCV64.LinuxRAM.read_put _ _ _
  have cb (x : Word) : csr_name_write_callback "fflags" x = pure () := by rfl
  have cb2 (x : Word) : csr_name_write_callback "fcsr" x = pure () := by rfl
  unfold accrue_fflags
  simp only [↓run_bind, readSome s .fcsr c sc, run_pure, fflags_dirty_policy, writeState]
  unfold accrue
  change (EStateM.run _ u) = _
  split
  · simp only [↓run_bind,dirtyRun,cb,cb2,run_pure,readSome _ _ _ later]
    rfl
  · simp only [↓run_bind,cb,cb2,run_pure,u,readUpdated,readSome _ _ _ (Discv5.RISCV64.LinuxRAM.read_put _ _ _)]
    try rfl

theorem rounding_run (s : Machine) (c : BitVec 32)
    (sc : s.regs.get? .fcsr = some c) (mode : _get_Fcsr_FRM c = 0) :
    (select_instr_or_fcsr_rm .RM_DYN).run s = .ok (some .RM_RNE) s := by
  simp only [select_instr_or_fcsr_rm,show (rounding_mode.RM_DYN == .RM_DYN) = true by decide,
    if_true,↓run_bind,readSome _ _ _ sc,mode,run_pure]
  rfl

theorem writeF0 (s : Machine) (status v : Word)
    (ss : s.regs.get? .mstatus = some status) :
    (wF_bits (.Fregidx 0) (v.setWidth 8)).run s =
      .ok () (dirty (put s .f0 (v.setWidth 8)) status) := by
  have supported : hartSupports .Ext_F = true := by decide +kernel
  have allowed : (assert (hartSupports .Ext_F) "extensions/FD/fdext_regs.sail:164.28-164.29" :
      SailM Unit) = pure () := by rw [supported]; rfl
  unfold wF_bits wF
  rw [run_bind,allowed,run_pure]
  dsimp only
  change ((LeanRV64D.writeReg .f0 (v.setWidth 8) >>= fun _ => dirty_fd_context ()) : SailM Unit).run s = _
  rw [run_bind,writeState]
  exact dirtyContext (put s .f0 (v.setWidth 8)) status
    ((getOther _ .f0 .mstatus _ (by decide)).trans ss)

theorem writeF1 (s : Machine) (status v : Word)
    (ss : s.regs.get? .mstatus = some status) :
    (wF_bits (.Fregidx 1) (v.setWidth 8)).run s =
      .ok () (dirty (put s .f1 (v.setWidth 8)) status) := by
  have supported : hartSupports .Ext_F = true := by decide +kernel
  have allowed : (assert (hartSupports .Ext_F) "extensions/FD/fdext_regs.sail:164.28-164.29" :
      SailM Unit) = pure () := by rw [supported]; rfl
  unfold wF_bits wF
  rw [run_bind,allowed,run_pure]
  dsimp only
  change ((LeanRV64D.writeReg .f1 (v.setWidth 8) >>= fun _ => dirty_fd_context ()) : SailM Unit).run s = _
  rw [run_bind,writeState]
  exact dirtyContext (put s .f1 (v.setWidth 8)) status
    ((getOther _ .f1 .mstatus _ (by decide)).trans ss)

theorem writeF10 (s : Machine) (status v : Word)
    (ss : s.regs.get? .mstatus = some status) :
    (wF_bits (.Fregidx 10) (v.setWidth 8)).run s =
      .ok () (dirty (put s .f10 (v.setWidth 8)) status) := by
  have supported : hartSupports .Ext_F = true := by decide +kernel
  have allowed : (assert (hartSupports .Ext_F) "extensions/FD/fdext_regs.sail:164.28-164.29" :
      SailM Unit) = pure () := by rw [supported]; rfl
  unfold wF_bits wF
  rw [run_bind,allowed,run_pure]
  dsimp only
  change ((LeanRV64D.writeReg .f10 (v.setWidth 8) >>= fun _ => dirty_fd_context ()) : SailM Unit).run s = _
  rw [run_bind,writeState]
  exact dirtyContext (put s .f10 (v.setWidth 8)) status
    ((getOther _ .f10 .mstatus _ (by decide)).trans ss)

theorem writeF11 (s : Machine) (status v : Word)
    (ss : s.regs.get? .mstatus = some status) :
    (wF_bits (.Fregidx 11) (v.setWidth 8)).run s =
      .ok () (dirty (put s .f11 (v.setWidth 8)) status) := by
  have supported : hartSupports .Ext_F = true := by decide +kernel
  have allowed : (assert (hartSupports .Ext_F) "extensions/FD/fdext_regs.sail:164.28-164.29" :
      SailM Unit) = pure () := by rw [supported]; rfl
  unfold wF_bits wF
  rw [run_bind,allowed,run_pure]
  dsimp only
  change ((LeanRV64D.writeReg .f11 (v.setWidth 8) >>= fun _ => dirty_fd_context ()) : SailM Unit).run s = _
  rw [run_bind,writeState]
  exact dirtyContext (put s .f11 (v.setWidth 8)) status
    ((getOther _ .f11 .mstatus _ (by decide)).trans ss)

theorem writeF12 (s : Machine) (status v : Word)
    (ss : s.regs.get? .mstatus = some status) :
    (wF_bits (.Fregidx 12) (v.setWidth 8)).run s =
      .ok () (dirty (put s .f12 (v.setWidth 8)) status) := by
  have supported : hartSupports .Ext_F = true := by decide +kernel
  have allowed : (assert (hartSupports .Ext_F) "extensions/FD/fdext_regs.sail:164.28-164.29" :
      SailM Unit) = pure () := by rw [supported]; rfl
  unfold wF_bits wF
  rw [run_bind,allowed,run_pure]
  dsimp only
  change ((LeanRV64D.writeReg .f12 (v.setWidth 8) >>= fun _ => dirty_fd_context ()) : SailM Unit).run s = _
  rw [run_bind,writeState]
  exact dirtyContext (put s .f12 (v.setWidth 8)) status
    ((getOther _ .f12 .mstatus _ (by decide)).trans ss)

theorem writeF17 (s : Machine) (status v : Word)
    (ss : s.regs.get? .mstatus = some status) :
    (wF_bits (.Fregidx 17) (v.setWidth 8)).run s =
      .ok () (dirty (put s .f17 (v.setWidth 8)) status) := by
  have supported : hartSupports .Ext_F = true := by decide +kernel
  have allowed : (assert (hartSupports .Ext_F) "extensions/FD/fdext_regs.sail:164.28-164.29" :
      SailM Unit) = pure () := by rw [supported]; rfl
  unfold wF_bits wF
  rw [run_bind,allowed,run_pure]
  dsimp only
  change ((LeanRV64D.writeReg .f17 (v.setWidth 8) >>= fun _ => dirty_fd_context ()) : SailM Unit).run s = _
  rw [run_bind,writeState]
  exact dirtyContext (put s .f17 (v.setWidth 8)) status
    ((getOther _ .f17 .mstatus _ (by decide)).trans ss)


end Libp2p.PeerScore.RISCV64
