import Proofs.PeerScoreRISCV64Arithmetic
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Binary64 (File)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem move_run (file : File) (d : Destination) (s : Machine) (status x : Word)
    (ss : s.regs.get? .mstatus = some status)
    (src : regidx) (hx : (rX_bits src).run s = .ok x s) :
    (Binary64.moveD file src (.Fregidx d.idx)).run s =
      .ok (RETIRE_SUCCESS,Binary64.write file (.Fregidx d.idx) x) (dirty (d.putLow s x) status) := by
  rw [Binary64.moveD,run_bind,hx]
  exact commit_run _ _ _ _ _ ss

theorem load_run (file : File) (d : Destination) (s : Machine) (status x : Word)
    (ss : s.regs.get? .mstatus = some status) (src : regidx) (imm : BitVec 12)
    (hx : (vmem_read src (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
       .ok (.Ok x) s) :
    (Binary64.loadD file imm src (.Fregidx d.idx)).run s =
      .ok (RETIRE_SUCCESS,Binary64.write file (.Fregidx d.idx) x) (dirty (d.putLow s x) status) := by
  simp only [Binary64.loadD,run_bind,hx,commit_run _ _ _ _ _ ss]

theorem store_run (file : File) (src : BitVec 5) (s t : Machine) (base : regidx) (imm : BitVec 12)
    (hx : (vmem_write base (sign_extend (m := 64) imm) 8 (file src) (.Store .Data) false false false).run s =
       .ok (.Ok true) t) :
    (Binary64.storeD file imm (.Fregidx src) base).run s = .ok (RETIRE_SUCCESS,file) t := by
  simp only [Binary64.storeD,Binary64.read,run_bind,hx,run_pure]

def cmpFlags (eq : Bool) (a b : Word) :=
  Binary64.flags (if eq then Decay.signalingNaN a || Decay.signalingNaN b
                  else Decay.isNaN a || Decay.isNaN b) false false false

def cmpWord (eq : Bool) (a b : Word) :=
  zero_extend (m := 64) (bool_to_bit (if eq then Binary64.eqValue a b else ScoreMeshLeave.Binary64.rvLess a b))

theorem compare_run (file : File) (s : Machine) (c : BitVec 32) (status : Word)
    (sc : s.regs.get? .fcsr = some c) (ss : s.regs.get? .mstatus = some status)
    (a b : BitVec 5) (eq : Bool) (dst : regidx) (reg : Register)
    (castWord : Word → RegisterType reg)
    (write : ∀ m w, (wX_bits dst w).run m = .ok () (put m reg (castWord w))) :
    (Binary64.compareD file (.Fregidx b) (.Fregidx a) dst eq).run s =
      .ok (RETIRE_SUCCESS,file)
        (put (accrue s c status (cmpFlags eq (file a) (file b))) reg
          (castWord (cmpWord eq (file a) (file b)))) := by
  simp only [Binary64.compareD,Binary64.read,run_bind,accrue_run _ _ _ sc ss,write,run_pure,
    cmpFlags,cmpWord]

theorem integer_run {s t : Machine} (file : File) (op : SailM ExecutionResult)
    (h : op.run s = .ok RETIRE_SUCCESS t) :
    ((do pure (← op,file) : SailM Binary64.Result).run s) = .ok (RETIRE_SUCCESS,file) t := by
  rw [run_bind,h]
  rfl

end Libp2p.PeerScore.RISCV64
