import Proofs.PeerScoreRISCV64Status
import Proofs.PeerScoreRISCV64Retire

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Binary64 (File)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def dirtyStatus (status : Word) :=
  Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange status 14 13 3#2) 63 63 1#1

def accruedStatus (c : BitVec 32) (status : Word) (ff : BitVec 5) :=
  if _get_Fcsr_FFLAGS c != (_get_Fcsr_FFLAGS c ||| ff) then dirtyStatus status else status

theorem accruedMstatus (s : Machine) (c : BitVec 32) (status : Word) (ff : BitVec 5)
    (ss : s.regs.get? .mstatus = some status) :
    (accrue s c status ff).regs.get? .mstatus = some (accruedStatus c status ff) := by
  unfold accrue accruedStatus
  split
  · exact Discv5.RISCV64.LinuxRAM.read_put _ _ _
  · exact (getOther s .fcsr .mstatus _ (by decide)).trans ss

theorem accruedControl (s : Machine) (c : BitVec 32) (status : Word) (ff : BitVec 5) :
    (accrue s c status ff).regs.get? .fcsr = some (sticky c ff) := by
  unfold accrue
  split
  · simp only [dirty,getOther _ .mstatus .fcsr _ (by decide)]
    exact Discv5.RISCV64.LinuxRAM.read_put _ _ _
  · exact Discv5.RISCV64.LinuxRAM.read_put _ _ _

theorem stickyMode (c : BitVec 32) (ff : BitVec 5) :
    _get_Fcsr_FRM (sticky c ff) = _get_Fcsr_FRM c := by
  simp only [_get_Fcsr_FRM, sticky, Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 3 at hi
  have ix : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases ix with rfl | rfl | rfl <;>
    simp [BitVec.extractLsb,Sail.BitVec.updateSubrange',BitVec.zeroExtend]

/-- Concrete writeback for the six volatile D registers in the image. -/
inductive Destination where
  | total | subtotal | left | right | zero | product

def Destination.idx : Destination → BitVec 5
  | .total => 0
  | .subtotal => 1
  | .left => 10
  | .right => 11
  | .zero => 12
  | .product => 17

def Destination.putLow (d : Destination) (s : Machine) (v : Word) : Machine :=
  match d with
  | .total => put s .f0 (v.setWidth 8)
  | .subtotal => put s .f1 (v.setWidth 8)
  | .left => put s .f10 (v.setWidth 8)
  | .right => put s .f11 (v.setWidth 8)
  | .zero => put s .f12 (v.setWidth 8)
  | .product => put s .f17 (v.setWidth 8)

theorem commit_run (file : File) (d : Destination) (s : Machine) (status v : Word)
    (ss : s.regs.get? .mstatus = some status) :
    (Binary64.commit file (.Fregidx d.idx) v).run s =
      .ok (RETIRE_SUCCESS,Binary64.write file (.Fregidx d.idx) v) (dirty (d.putLow s v) status) := by
  cases d <;> simp only [Binary64.commit,Destination.putLow,Destination.idx,run_bind,run_pure,
    writeF0 s status v ss,writeF1 s status v ss,writeF10 s status v ss,
    writeF11 s status v ss,writeF12 s status v ss,writeF17 s status v ss]

def writeResult (d : Destination) (s : Machine) (c : BitVec 32) (status : Word) (ans : BitVec 5 × Word) :=
  dirty (d.putLow (accrue s c status ans.1) ans.2) (accruedStatus c status ans.1)

theorem binary_run (file : File) (d : Destination) (s : Machine) (c : BitVec 32)
    (status : Word) (sc : s.regs.get? .fcsr = some c) (mode : _get_Fcsr_FRM c = 0)
    (ss : s.regs.get? .mstatus = some status)
    (a b : BitVec 5) (op : Word → Word → BitVec 5 × Word) :
    (Binary64.binary file (.Fregidx b) (.Fregidx a) .RM_DYN (.Fregidx d.idx) op).run s =
      .ok (RETIRE_SUCCESS, Binary64.write file (.Fregidx d.idx) (op (file a) (file b)).2)
        (writeResult d s c status (op (file a) (file b))) := by
  simp only [Binary64.binary,Binary64.read,↓run_bind,rounding_run _ _ sc mode,
    accrue_run _ _ _ sc ss,commit_run file d _ _ _ (accruedMstatus s c status _ ss),writeResult]

theorem convert_run (convertValue : Word → BitVec 5 × Word) (file : File) (d : Destination) (s : Machine) (c : BitVec 32)
    (status : Word) (sc : s.regs.get? .fcsr = some c) (mode : _get_Fcsr_FRM c = 0)
    (ss : s.regs.get? .mstatus = some status)
    (src : regidx) (x : Word) (hx : (rX_bits src).run s = .ok x s) :
    (Binary64.convertWith convertValue file src .RM_DYN (.Fregidx d.idx)).run s =
      .ok (RETIRE_SUCCESS, Binary64.write file (.Fregidx d.idx)
         (convertValue x).2)
        (writeResult d s c status (convertValue x)) := by
  unfold Binary64.convertWith
  rw [run_bind,hx]
  dsimp only
  rw [run_bind,rounding_run s c sc mode]
  dsimp only
  generalize convertValue x = ans
  obtain ⟨ff,v⟩ := ans
  rw [run_bind,accrue_run _ _ _ sc ss]
  exact commit_run _ _ _ _ _ (accruedMstatus s c status ff ss)

theorem min_run (file : File) (d : Destination) (s : Machine) (c : BitVec 32)
    (status : Word) (sc : s.regs.get? .fcsr = some c)
    (ss : s.regs.get? .mstatus = some status) (a b : BitVec 5) :
    (Binary64.minD file (.Fregidx b) (.Fregidx a) (.Fregidx d.idx)).run s =
      .ok (RETIRE_SUCCESS, Binary64.write file (.Fregidx d.idx) (Binary64.minValue (file a) (file b)))
        (writeResult d s c status ((fle_D (file a) (file b) true).2, Binary64.minValue (file a) (file b))) := by
  simp only [Binary64.minD,Binary64.read,↓run_bind,accrue_run _ _ _ sc ss,
    commit_run file d _ _ _ (accruedMstatus s c status _ ss),writeResult]

end Libp2p.PeerScore.RISCV64
