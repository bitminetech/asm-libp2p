import Models.PeerScoreRISCV64
import Models.PeerScoreRISCV64Binary64

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions

def executeScalar : instruction → Binary64.File → SailM Binary64.Result
  | .DIV (b,a,d,u) => fun file => do pure (← execute_DIV b a d u,file)
  | .LOAD_FP (n,a,d,8) => fun file => Binary64.loadD file n a d
  | .STORE_FP (n,b,a,8) => fun file => Binary64.storeD file n b a
  | .F_UN_F_TYPE_D (a,d,.FMV_D_X) => fun file => Binary64.moveD file a d
  | .F_UN_RM_XF_TYPE_D (a,rm,d,.FCVT_D_LU) => fun file => Binary64.convert file a rm d
  | .F_BIN_F_TYPE_D (b,a,d,.FMIN_D) => fun file => Binary64.minD file b a d
  | .F_BIN_X_TYPE_D (b,a,d,.FEQ_D) => fun file => Binary64.compareD file b a d true
  | .F_BIN_X_TYPE_D (b,a,d,.FLT_D) => fun file => Binary64.compareD file b a d false
  | .F_BIN_RM_TYPE_D (b,a,rm,d,.FADD_D) =>
    fun file => Binary64.binary file b a rm d (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y))
  | .F_BIN_RM_TYPE_D (b,a,rm,d,.FSUB_D) =>
    fun file => Binary64.binary file b a rm d (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvSub x y))
  | .F_BIN_RM_TYPE_D (b,a,rm,d,.FMUL_D) =>
    fun file => Binary64.binary file b a rm d (fun x y => Binary64.product (Decay.canonicalProduct x y))
  | i => fun file => do pure (← Libp2p.ShellAddress.RISCV64.executeScalar i,file)

def executeLeaf (i : instruction) : Binary64.File → SailM Binary64.Result :=
  match expand i with
  | some (.ExecuteAs scalar) => executeScalar scalar
  | _ => executeScalar i

def retireDecoded (width : Nat) (i : instruction) (file : Binary64.File) : SailM (Bool × Binary64.File) := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← executeLeaf i file with
  | (.Retire_Success (),after) =>
    tick_pc ()
    pure (true,after)
  | (_,after) => pure (false,after)


end Libp2p.PeerScore.RISCV64
