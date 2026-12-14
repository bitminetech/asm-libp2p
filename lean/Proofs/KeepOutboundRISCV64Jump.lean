import Proofs.KeepOutboundRISCV64LoopState
import Proofs.KeepOutboundRISCV64Call

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Reference.KeepOutbound
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


abbrev callSite (d : Fin 3) : Fin 83 := lookupIndex d
def resumeSite (d : Fin 3) : Fin 83 := match d with
  | 0 => 30
  | 1 => 44
  | 2 => 54

def resumePC (c : Call) (d : Fin 3) := sitePC c.base (resumeSite d)
def enter (c : Call) (d : Fin 3) (t : Machine) :=
  put (put (put (prepare c.base (callSite d) t) .nextPC (outboundBase c.base)) .x1 (resumePC c d))
    .PC (outboundBase c.base)

theorem resumeNext (d : Fin 3) (c : Call) : sequential c.base (callSite d) = resumePC c d := by
  apply pc_next
  have choices : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases choices with rfl|rfl|rfl <;> rfl

theorem jump (e : Entry c p s saved) (d : Fin 3) (live : Live c p s t (callSite d)) :
    ClosedStep c p (callSite d) t (enter c d t) := by
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base (callSite d) u
  have ready := live_peers live writes safe
  have st : Stable p s m := stable_put ready.stable .nextPC _ rfl
  have pc : m.regs.get? .PC = some (sitePC c.base (callSite d)) :=
    (read_put_other _ _ _ _ (by decide)).trans ready.pc
  have target : sitePC c.base (callSite d) + (lookupDisplacement d).signExtend 64 = outboundBase c.base := by
    rw [(lookup_decodes d).2.2.2,BitVec.ofNat_add]
    change c.base + N (lookupSite d).offset + -(1008 + N (lookupSite d).offset) = c.base - 1008
    bv_omega
  have link : m.regs.get? .nextPC = some (resumePC c d) := (read_put _ _ _).trans (congrArg some (resumeNext d c))
  have instr := MplexHeader.RISCV64.execute_call m _ _ (lookupDisplacement d)
    pc link (by rw [target];exact halfword_aligned_of_toNat _ e.calleeEven) (e.profile m st).1
  rw [target] at instr
  have eff : (executeScalar (siteAt (callSite d)).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC (outboundBase c.base)) .x1 (resumePC c d)) := by
    have shape : (siteAt (callSite d)).scalar = .JAL (lookupDisplacement d,.Regidx 1) := (lookup_decodes d).2.1
    rw [shape]
    exact instr
  have next : (put (put m .nextPC (outboundBase c.base)) .x1 (resumePC c d)).regs.get? .nextPC =
      some (outboundBase c.base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have step := (context e ready.stable ready.image _ ready.pc).retire eff _ next
  have observedEq : observed c.base (callSite d) u = eventAt c (callSite d) := by
    have choices : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases choices with rfl|rfl|rfl <;> rfl
  simpa only [u,m,enter,prepare,put_peers] using one e ready step observedEq

theorem enter_keeps {r : GPR} {x : Address} {d : Fin 3} (diff : r.reg ≠ .x1) (h : r.get t x) :
    r.get (enter c d t) x := by
  unfold GPR.get enter
  rw [read_put_other _ _ _ _ r.pc_ne.symm,read_put_other _ _ _ _ diff,
    read_put_other _ _ _ _ r.next_ne.symm]
  exact prepare_get h

end Libp2p.KeepOutbound.RISCV64
