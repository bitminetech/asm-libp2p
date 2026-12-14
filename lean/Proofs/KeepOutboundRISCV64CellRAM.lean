import Proofs.KeepOutboundRISCV64CellOps
import Proofs.PeerConnsRISCV64RAM
import Proofs.MuxRstRISCV64Support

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


open MuxRst.RISCV64 (patchU32 patchU32_outside)
variable {k l : Nat} {ps : List Peer} {v : Peer}

open MuxRst.RISCV64 (vmem_write_U32 execute_store_U32 patchU32_commute_peers)

def atCell (c : Call) (i : Fin 83) (write : Bool) (k : Nat) : Observation :=
  {eventAt c i with data := some (write,c.cell k,4)}

theorem cellAligned (e : Entry c p s saved) (k : Nat) : (c.cell k).toNat % 4 = 0 := by
  have h := e.arrayAligned
  simp only [Call.cell,BitVec.toNat_add,BitVec.toNat_ofNat]
  simp [Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,show c.array.toNat % 4 = 0 by omega]

theorem cellObserved {r : GPR} (addr : r.get t (c.cell k)) (w : Bool) :
    dataAccess t r.idx 0 4 w = some (w,c.cell k,4) := by
  unfold dataAccess
  rw [GPR.read addr]
  change some (w,c.cell k + 0#64,4) = _
  rw [BitVec.add_zero]

theorem loadCell (e : Entry c p s saved) (live : Live c p s t i)
    (src dst : GPR) (shape : (siteAt i).scalar = .LOAD (0,.Regidx src.idx,.Regidx dst.idx,true,4))
    (hk : k < c.input.peers.length) (addr : src.get t (c.cell k))
    (cell : mappedBytes (p.view t) (c.cell k) 4 = v) :
    ExactStep c p (atCell c i false k) t (advance c.base i t dst (v.setWidth 64)) := by
  apply exact_register e live dst _
  · intro writes safe
    let m := prepare c.base i (applyPeerWrites t writes)
    have st : Stable p s m := stable_put (registers_peer live.stable writes safe) .nextPC _ rfl
    have grant : Readable c (c.cell k) 4 := .inr (.inr (.inr (cellSpan e hk)))
    obtain ⟨status,mode,h1,h2,h3,h4⟩ := e.dataProfile m st
    have ram := PeerConns.RISCV64.phase_vmem_from_RAM (.Regidx src.idx) status mode h1 h2 h3 h4
      (e.read m st _ 4 (.inl rfl) grant).ordinary (cellAligned e k)
      (GPR.read (prepare_get (base:=c.base) (i:=i) (peer_get addr writes)))
      (BitVec.add_zero _) (e.readUnmasked m st _ 4 grant)
    have data : mappedBytes (p.view m) (c.cell k) 4 = v := by
      change mappedBytes (p.view (applyPeerWrites t writes)) _ 4 = _
      rw [mappedBytes_peers p t _ 4 writes (fun w h => peer_apart grant (safe w h))]
      exact cell
    rw [data] at ram
    rw [shape]
    exact ListOutbound.RISCV64.execute_load32 m _ _ v _ (dst.write m _) ram
  · intro writes
    unfold observed
    rw [shape]
    change (⟨(eventAt c i).pc, (eventAt c i).granules, dataAccess _ src.idx 0 4 false⟩ : Observation) = _
    rw [cellObserved (peer_get addr writes)];rfl

def storeCell (c : Call) (p : Mapping) (i : Fin 83) (t : Machine) (k : Nat) (v : Peer) :=
  put (patchU32 (prepare c.base i t) (p.physical (c.cell k)) v) .PC (sequential c.base i)

theorem writeCell (e : Entry c p s saved) (live : Live c p s t i)
    (src dst : GPR) (shape : (siteAt i).scalar = .STORE (0,.Regidx src.idx,.Regidx dst.idx,4))
    (hk : k < c.input.peers.length) (addr : dst.get t (c.cell k))
    (value : src.get t (v.setWidth 64)) :
    ExactStep c p (atCell c i true k) t (storeCell c p i t k v) := by
  intro writes safe
  let m := prepare c.base i (applyPeerWrites t writes)
  have ready := live_peers live writes safe
  have st : Stable p s m := stable_put ready.stable .nextPC _ rfl
  have ram := vmem_write_U32 (.Regidx dst.idx) ((v.setWidth 64).setWidth 32)
    (e.writeCell m st k hk) (cellAligned e k)
    (GPR.read (prepare_get (base:=c.base) (i:=i) (peer_get addr writes)))
  have eff := execute_store_U32 m _ (v.setWidth 64) (.Regidx src.idx) (.Regidx dst.idx)
    (GPR.read (prepare_get (peer_get value writes))) ram
  rw [show (v.setWidth 64).setWidth 32 = v by simp] at eff
  have effect : (executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (patchU32 m (p.physical (c.cell k)) v) := by
    rw [shape];exact eff
  have fetched := (context e ready.stable ready.image i ready.pc).retire effect
    (sequential c.base i) (read_put _ _ _)
  have obs : observed c.base i (applyPeerWrites t writes) = atCell c i true k := by
    unfold observed
    rw [shape]
    change (⟨(eventAt c i).pc, (eventAt c i).granules, dataAccess _ dst.idx 0 4 true⟩ : Observation) = _
    rw [cellObserved (peer_get addr writes)];rfl
  have apart : ∀ w ∈ writes, ∀ l < 4, w.1 ≠ p.physical (c.cell k) + N l := by
    intro w hw l hl
    rw [← e.cellContiguous k hk l hl]
    exact (peer_apart (.inr (.inr (.inr (cellSpan e hk)))) (safe w hw) l hl).symm
  simpa only [m,storeCell,prepare,put_peers,patchU32_commute_peers _ _ _ writes apart]
    using oneAt e ready fetched obs

end Libp2p.KeepOutbound.RISCV64
