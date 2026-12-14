import Proofs.QAckedRISCV64Memory

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}

open MplexHeader.RISCV64 (jumpOffset jumpImmediate)

def enter (c : Call) (t : Machine) :=
  put (put (put (prepare c.base 21 t) .nextPC c.leaf.base) .x1 c.leaf.stop) .PC c.leaf.base

theorem jump (e : Entry c p s saved) (live : Live c p s t 21) :
    ClosedStep c p 21 t (enter c t) := by
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 21 u
  have ready := live_peers live writes safe
  have st : Stable p s m := stable_put ready.stable .nextPC _ rfl
  have pc : m.regs.get? .PC = some (sitePC c.base 21) :=
    (read_put_other _ _ _ _ (by decide)).trans ready.pc
  have target : sitePC c.base 21 + (jumpOffset immediate).signExtend 64 = c.leaf.base := by
    change c.base + 42#64 + (jumpOffset (jumpImmediate (placement.delta - 42#64))).signExtend 64 =
      c.base + placement.delta
    rw [placement.fits, BitVec.add_assoc,BitVec.add_comm (42#64),BitVec.sub_add_cancel]
  have resumes : sequential c.base 21 = c.leaf.stop := by
    change c.base + 42#64 + 4#64 = c.base + 46#64
    rw [BitVec.add_assoc]
    rfl
  have link : m.regs.get? .nextPC = some c.leaf.stop := (read_put _ _ _).trans (congrArg some resumes)
  have instr := MplexHeader.RISCV64.execute_call m (sitePC c.base 21) c.leaf.stop (jumpOffset immediate)
    pc link (by rw [target];exact halfword_aligned_of_toNat _ e.calleeEven) (e.profile m st).1
  rw [target] at instr
  have effect : (executeScalar (siteAt 21).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC c.leaf.base) .x1 c.leaf.stop) := instr
  have next : (put (put m .nextPC c.leaf.base) .x1 c.leaf.stop).regs.get? .nextPC =
      some c.leaf.base := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have step := (context e ready.stable ready.image 21 ready.pc).retire effect _ next
  simpa only [u,m,enter,prepare,put_peers] using one e ready step rfl

theorem enter_keeps {r : GPR} {x : Address} (diff : r.reg ≠ .x1) (h : r.get t x) :
    r.get (enter c t) x := by
  unfold GPR.get enter
  rw [read_put_other _ _ _ _ r.pc_ne.symm,read_put_other _ _ _ _ diff,
    read_put_other _ _ _ _ r.next_ne.symm]
  exact prepare_get h

theorem closed_move (e : Entry c p s saved) (live : Live c p s t i)
    (src dst : GPR) (shape : (siteAt i).scalar = .RTYPE (.Regidx src.idx, .Regidx 0, .Regidx dst.idx, .ADD))
    {x : Address} (reg : src.get t x) (silent : (eventAt c i).data = none) :
    ClosedStep c p i t (advance c.base i t dst x) := by
  apply closed_register e live dst x
  · intro writes _
    rw [shape]
    exact ShellSize.RISCV64.execute_add _ _ _ _ (0#64) x _ (zero_read _)
      (GPR.read (prepare_get (peer_get reg writes))) (by rw [BitVec.zero_add];exact dst.write _ x)
  · intro writes
    unfold observed
    rw [shape]
    exact (show (⟨(eventAt c i).pc,(eventAt c i).granules,none⟩ : Observation) = eventAt c i from
      by rw [← silent])

end Libp2p.QAcked.RISCV64
