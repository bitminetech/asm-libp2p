import LeanRV64D.InstsEnd

noncomputable section

namespace Libp2p.RISCV64.FFlags

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open LeanRV64D.ExecutionResult LeanRV64D.CSRAccessType

/-- Specialize the pinned CSR read dispatcher to selector 0x001. -/
def readFFlags : SailM (BitVec 64) := do
  pure (zero_extend (m := 64) (_get_Fcsr_FFLAGS (← readReg .fcsr)))

/-- The pinned CSR dispatcher specialized at selector 0x001. -/
private def doCSRFFlags (rs1_val : BitVec 64) (rd : regidx) (op : csrop)
    (access_type : CSRAccessType) : SailM ExecutionResult := do
  let csr := 1#12
  match (← (check_CSR_result csr (← readReg .cur_privilege) access_type)) with
  | .CSR_Illegal () => (pure (Illegal_Instruction ()))
  | .CSR_Virtual () => (pure (Virtual_Instruction ()))
  | .CSR_Check_OK () =>
    (do
      if ((LeanRV64D.Functions.not (ext_check_CSR csr (← readReg .cur_privilege) access_type)) : Bool)
      then (pure (Ext_CSR_Check_Failure ()))
      else
        (do
          let read_val ← (( do
            if ((bne access_type CSRWrite) : Bool)
            then readFFlags
            else (pure (zeros (n := 64))) ) : SailM xlenbits )
          let dest_val ← (pure read_val : SailM xlenbits)
          if ((access_type == CSRRead) : Bool)
          then
            (do
              (csr_id_read_callback csr dest_val)
              (wX_bits rd dest_val)
              (pure RETIRE_SUCCESS))
          else
            (do
              let write_val : xlenbits :=
                match op with
                | .CSRRW => rs1_val
                | .CSRRS => (read_val ||| rs1_val)
                | .CSRRC => (read_val &&& (Complement.complement rs1_val))
              match (← (write_CSR csr write_val)) with
              | .Ok final_val =>
                (do
                  (wX_bits rd dest_val)
                  (csr_id_write_callback csr final_val)
                  (pure RETIRE_SUCCESS))
              | .Err () => (pure (Illegal_Instruction ())))))

/-- Exact CSRRS at selector 0x001 and destination x0. -/
def csrSetFFlags (source : regidx) : SailM ExecutionResult := do
  let accessType := csr_access_type .CSRRS (zreg == zreg) (source == zreg)
  doCSRFFlags (← rX_bits source) zreg .CSRRS accessType

def fflagsResult (rs1 : BitVec 64) : SailM ExecutionResult := do
  match ← check_CSR_result 1#12 (← readReg .cur_privilege) .CSRReadWrite with
  | .CSR_Illegal () => pure (.Illegal_Instruction ())
  | .CSR_Virtual () => pure (.Virtual_Instruction ())
  | .CSR_Check_OK () =>
    let _ ← readReg .cur_privilege
    let value ← readFFlags
    match ← write_CSR 1#12 (value ||| rs1) with
    | .Ok finalValue =>
      wX_bits zreg value
      csr_id_write_callback 1#12 finalValue
      pure RETIRE_SUCCESS
    | .Err () => pure (.Illegal_Instruction ())

theorem csrSetNonzero (source : regidx) (readWrite : (source == zreg) = false) :
    csrSetFFlags source = (do fflagsResult (← rX_bits source)) := by
  unfold csrSetFFlags
  rw [readWrite]
  have effect (v : BitVec 64) : doCSRFFlags v zreg .CSRRS .CSRReadWrite = fflagsResult v := by
    unfold doCSRFFlags fflagsResult
    have read : (CSRReadWrite != CSRWrite) = true := rfl
    have write : (CSRReadWrite == CSRRead) = false := rfl
    simp only [read, write, ext_check_CSR, Functions.not, Bool.not_true, Bool.false_eq_true, if_false, if_pos True.intro]
    rfl
  simp only [csr_access_type, effect]

end Libp2p.RISCV64.FFlags
