import Reference.PeerScore
import Models.RISCV64FFlags

noncomputable section

namespace Libp2p.PeerScore.RISCV64.Binary64
open LeanRV64D LeanRV64D.Functions
open ScoreMeshLeave.Binary64
open Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail

/-- The imported snapshot gives RegisterType .f0 only eight bits. File
    supplies the complete RV64D register bank. The Sail state retains each
    low byte and handles FCSR, dirty context, memory and the integer file. -/
abbrev File := BitVec 5 → Word
abbrev Result := ExecutionResult × File

def read (file : File) (r : fregidx) : Word :=
  match r with
  | .Fregidx n => file n

def write (file : File) (r : fregidx) (v : Word) : File :=
  match r with
  | .Fregidx n => fun j => if j = n then v else file j

def commit (file : File) (rd : fregidx) (v : Word) : SailM Result := do
  wF_bits rd (v.setWidth 8)
  pure (RETIRE_SUCCESS, write file rd v)

def loadD (file : File) (imm : BitVec 12) (src : regidx) (rd : fregidx) : SailM Result := do
  let offset := sign_extend (m := 64) imm
  match ← vmem_read src offset 8 (.Load .Data) false false false with
  | .Ok v => commit file rd v
  | .Err e => pure (e,file)

def storeD (file : File) (imm : BitVec 12) (rs : fregidx) (base : regidx) : SailM Result := do
  let offset := sign_extend (m := 64) imm
  match ← vmem_write base offset 8 (read file rs) (.Store .Data) false false false with
  | .Ok true => pure (RETIRE_SUCCESS,file)
  | .Ok false => pure (.Illegal_Instruction (),file)
  | .Err e => pure (e,file)

def moveD (file : File) (src : regidx) (rd : fregidx) : SailM Result := do
  commit file rd (← rX_bits src)


/-- The pinned D dispatcher leaves these arithmetic primitives external.
    Specialize to RNE, preserving the pinned register and FCSR operations. -/
def flags (invalid overflow underflow inexact : Bool) : BitVec 5 :=
  (if invalid then 16 else 0) ||| (if overflow then 4 else 0) |||
  (if underflow then 2 else 0) ||| (if inexact then 1 else 0)

def rounded (v : Word × BehaviourPenalty.Exceptions) : BitVec 5 × Word :=
  (flags v.2.invalid v.2.overflow v.2.underflow v.2.inexact, v.1)

def product (v : Word × Decay.Flags) : BitVec 5 × Word :=
  (flags v.2.invalid v.2.overflow v.2.underflow v.2.inexact, v.1)

def binary (file : File) (rs2 rs1 : fregidx) (rm : rounding_mode) (rd : fregidx)
    (op : Word → Word → BitVec 5 × Word) : SailM Result := do
  let a := read file rs1
  let b := read file rs2
  match ← select_instr_or_fcsr_rm rm with
  | some .RM_RNE =>
    let (ff, v) := op a b
    accrue_fflags ff
    commit file rd v
  | _ => pure (.Illegal_Instruction (),file)

def convertWith (convertValue : Word → BitVec 5 × Word) (file : File) (rs1 : regidx) (rm : rounding_mode) (rd : fregidx) : SailM Result := do
  let a ← rX_bits rs1
  match ← select_instr_or_fcsr_rm rm with
  | some .RM_RNE =>
    let (ff, v) := convertValue a
    accrue_fflags ff
    commit file rd v
  | _ => pure (.Illegal_Instruction (),file)

def convert := convertWith (fun a => rounded (BehaviourPenalty.roundedCount a))

def eqValue (a b : Word) : Bool :=
  !Decay.isNaN a && !Decay.isNaN b && (a == b || (Decay.isZero a && Decay.isZero b))

def compareD (file : File) (rs2 rs1 : fregidx) (rd : regidx) (eq : Bool) : SailM Result := do
  let a := read file rs1
  let b := read file rs2
  let invalid := if eq then Decay.signalingNaN a || Decay.signalingNaN b
                 else Decay.isNaN a || Decay.isNaN b
  let result := if eq then eqValue a b else rvLess a b
  accrue_fflags (flags invalid false false false)
  wX_bits rd (zero_extend (m := 64) (bool_to_bit result))
  pure (RETIRE_SUCCESS,file)

/-- FMIN.D uses minimumNumber. The caller separately propagates NaNs. -/
def minValue (a b : Word) : Word :=
  if f_is_NaN_D a && f_is_NaN_D b then canonical_NaN_D ()
  else if f_is_NaN_D a then b
  else if f_is_NaN_D b then a
  else if f_is_neg_zero_D a && f_is_pos_zero_D b then a
  else if f_is_neg_zero_D b && f_is_pos_zero_D a then b
  else if (fle_D a b true).1 then a else b

def minD (file : File) (rs2 rs1 rd : fregidx) : SailM Result := do
  let a := read file rs1
  let b := read file rs2
  accrue_fflags (fle_D a b true).2
  commit file rd (minValue a b)

end Libp2p.PeerScore.RISCV64.Binary64
