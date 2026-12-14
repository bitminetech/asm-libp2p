import Models.RISCV64FFlags
import Models.YamuxHeaderRISCV64

noncomputable section

namespace Libp2p.RISCV64.FFlags

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open LeanRV64D.CSRAccessType LeanRV64D.ExecutionResult

private abbrev State := YamuxHeader.RISCV64.Machine
private abbrev put := YamuxHeader.RISCV64.put

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (s : State) :
    ((a >>= k : SailM β).run s) =
      match a.run s with
      | .ok v s' => (k v).run s'
      | .error err s' => .error err s' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a s <;> rfl

private theorem run_pure {α : Type} (v : α) (s : State) :
    (pure v : SailM α).run s = .ok v s := rfl

private theorem readSome (s : State) (r : Register) (v : RegisterType r)
    (h : s.regs.get? r = some v) :
    (LeanRV64D.readReg r).run s = .ok v s := by
  unfold LeanRV64D.readReg Sail.ConcurrencyInterfaceV1.PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM State).run s = .ok s s := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

private theorem writeState (s : State) (r : Register) (v : RegisterType r) :
    (LeanRV64D.writeReg r v).run s = .ok () (put s r v) := rfl

private theorem readUpdated (s : State) (r : Register) (v : RegisterType r) :
    (LeanRV64D.readReg r).run (put s r v) = .ok v (put s r v) := by
  apply readSome
  simp [put, YamuxHeader.RISCV64.put]

private theorem getOther (s : State) (written read : Register) (value : RegisterType written)
    (different : read ≠ written) :
    (put s written value).regs.get? read = s.regs.get? read := by
  unfold put YamuxHeader.RISCV64.put
  rw [Std.ExtDHashMap.get?_insert]
  simp [Ne.symm different]

private theorem specializeWrite (v : BitVec 64) :
    write_CSR 1#12 v =
      (do
        write_fcsr (_get_Fcsr_FRM (← readReg .fcsr)) (Sail.BitVec.extractLsb v 4 0)
        pure (.Ok (zero_extend (m := 64) (_get_Fcsr_FFLAGS (← readReg .fcsr))))) := by
  rfl

def withFflags (s : State) (control : BitVec 32) (status : BitVec 64) (flags : BitVec 5) :
    State :=
  let updatedFRM := Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)
  let updatedFlags := Sail.BitVec.updateSubrange updatedFRM 4 0 flags
  let updatedFS := Sail.BitVec.updateSubrange status 14 13 3#2
  let updatedSD := Sail.BitVec.updateSubrange updatedFS 63 63 1#1
  put (put (put (put s .fcsr updatedFRM) .fcsr updatedFlags) .mstatus updatedFS) .mstatus updatedSD

theorem writeControl (s : State) (control : BitVec 32) (status : BitVec 64)
    (fcsr : s.regs.get? .fcsr = some control) (mstatus : s.regs.get? .mstatus = some status)
    (flags : BitVec 5) :
    (write_fcsr (_get_Fcsr_FRM control) flags).run s = .ok () (withFflags s control status flags) := by
  let frm := Sail.BitVec.updateSubrange control 7 5 (_get_Fcsr_FRM control)
  let fflags := Sail.BitVec.updateSubrange frm 4 0 flags
  let stage1 := put s .fcsr frm
  let stage2 := put stage1 .fcsr fflags
  let fs := Sail.BitVec.updateSubrange status 14 13 3#2
  let stage3 := put stage2 .mstatus fs
  let sd := Sail.BitVec.updateSubrange fs 63 63 1#1
  let stage4 := put stage3 .mstatus sd
  have atMstatus : stage2.regs.get? .mstatus = some status := by
    simp only [stage2, stage1, getOther _ .fcsr .mstatus _ (by decide), mstatus]
  have supported : hartSupports .Ext_F = true := by decide +kernel
  have zfinx : hartSupports .Ext_Zfinx = false := by decide +kernel
  have callback : ∀ value : BitVec 64, long_csr_write_callback "mstatus" "mstatush" value = pure () := by
    intro value
    rfl
  have atStage4 : (dirty_fd_context ()).run stage2 = .ok () stage4 := by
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
  have present : (dirty_fd_context_if_present ()).run stage2 = (dirty_fd_context ()).run stage2 := by
    unfold dirty_fd_context_if_present
    rw [supported, zfinx]
    rfl
  unfold write_fcsr
  rw [run_bind, readSome s .fcsr control fcsr]
  dsimp only
  rw [run_bind, writeState]
  change (_ : SailM Unit).run stage1 = _
  rw [run_bind, readUpdated s .fcsr frm]
  dsimp only
  rw [run_bind, writeState]
  exact present.trans atStage4

theorem setStickyFFlags (s : State) (source : regidx) (sourceValue : BitVec 64)
    (readWrite : (source == zreg) = false)
    (readSource : (rX_bits source).run s = .ok sourceValue s)
    (priv : Privilege) (privilege : s.regs.get? .cur_privilege = some priv)
    (allow : (check_CSR_result 1#12 priv .CSRReadWrite).run s = .ok (.CSR_Check_OK ()) s)
    (control : BitVec 32) (status : BitVec 64)
    (fcsr : s.regs.get? .fcsr = some control) (mstatus : s.regs.get? .mstatus = some status) :
    (csrSetFFlags source).run s =
      .ok (.Retire_Success ())
        (withFflags s control status (_get_Fcsr_FFLAGS control ||| sourceValue.setWidth 5)) := by
  rw [csrSetNonzero source readWrite, run_bind, readSource]
  dsimp only [fflagsResult]
  rw [run_bind, readSome s .cur_privilege priv privilege]
  dsimp only
  rw [run_bind, allow]
  dsimp only
  rw [run_bind, readSome s .cur_privilege priv privilege]
  dsimp only
  have previous : readFFlags.run s = .ok (zero_extend (m := 64) (_get_Fcsr_FFLAGS control)) s := by
    unfold readFFlags
    rw [run_bind, readSome s .fcsr control fcsr]
    rfl
  rw [run_bind, previous]
  dsimp only
  rw [run_bind, specializeWrite, run_bind, readSome s .fcsr control fcsr]
  dsimp only
  let flags := _get_Fcsr_FFLAGS control ||| sourceValue.setWidth 5
  have lowBits : Sail.BitVec.extractLsb
      (zero_extend (m := 64) (_get_Fcsr_FFLAGS control) ||| sourceValue) 4 0 = flags := by
    change ((BitVec.setWidth 64 (_get_Fcsr_FFLAGS control) ||| sourceValue).extractLsb' 0 5) = _
    rw [BitVec.extractLsb'_or]
    rw [BitVec.extractLsb'_setWidth_of_le (by decide), BitVec.extractLsb'_eq_self,
      ← BitVec.setWidth_eq_extractLsb' (by decide)]
  rw [lowBits, run_bind, writeControl s control status fcsr mstatus flags]
  dsimp only
  let final := withFflags s control status flags
  have fcsrKnown : final.regs.get? .fcsr =
      some (Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange control 7 5
        (_get_Fcsr_FRM control)) 4 0 flags) := by
    simp only [final, withFflags,
      getOther _ .mstatus .fcsr _ (by decide)]
    simp [put, YamuxHeader.RISCV64.put]
  rw [run_bind, readSome final .fcsr _ fcsrKnown]
  simp only [run_pure]
  rfl

private theorem readFPEnable (s : State) (isa status : BitVec 64)
    (misa : s.regs.get? .misa = some isa) (mstatus : s.regs.get? .mstatus = some status)
    (supportsFloat : _get_Misa_F isa = 1#1) (context : _get_Mstatus_FS status ≠ 0#2) :
    (currentlyEnabled .Ext_F).run s = .ok true s := by
  rw [currentlyEnabled]
  have csr : currentlyEnabled .Ext_Zicsr = pure true := by
    rw [currentlyEnabled]
    have supported : hartSupports .Ext_Zicsr = true := by decide +kernel
    rw [supported]
  have supported : hartSupports .Ext_F = true := by decide +kernel
  rw [csr, supported, run_bind, readSome s .misa isa misa]
  dsimp only
  rw [run_bind, readSome s .mstatus status mstatus]
  simp [supportsFloat, context]

theorem allowUserFFlags (s : State) (isa status : BitVec 64)
    (misa : s.regs.get? .misa = some isa) (mstatus : s.regs.get? .mstatus = some status)
    (supportsFloat : _get_Misa_F isa = 1#1) (context : _get_Mstatus_FS status ≠ 0#2)
    (zfinx : (currentlyEnabled .Ext_Zfinx).run s = .ok false s) :
    (check_CSR_result 1#12 .User .CSRReadWrite).run s = .ok (.CSR_Check_OK ()) s := by
  have access : is_CSR_accessible 1#12 .User .CSRReadWrite =
      (do pure ((← currentlyEnabled .Ext_F) || (← currentlyEnabled .Ext_Zfinx))) := rfl
  have priv : check_CSR_priv 1#12 .User = pure true := rfl
  have raw : check_CSR_access 1#12 .CSRReadWrite = true := rfl
  have state : stateen_allows_CSR_access 1#12 .User .CSRReadWrite = pure true := by
    unfold stateen_allows_CSR_access
    have supported : hartSupports .Ext_Zfinx = false := by decide +kernel
    simp [supported]
  have available := readFPEnable s isa status misa mstatus supportsFloat context
  unfold check_CSR_result check_CSR
  simp only [access, priv, raw, state, run_bind, run_pure, available, zfinx]
  rfl

end Libp2p.RISCV64.FFlags
