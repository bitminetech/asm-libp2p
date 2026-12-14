import Proofs.QEvDropRISCV64Frame
import Proofs.MplexHeaderRISCV64
import Proofs.KeepOutboundRISCV64BranchOps

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

theorem enterLeaf_reg {base : Address} {s : Machine} {r : Register}
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterLeaf base s).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ ra).trans
    ((read_put_other _ _ _ _ next).trans (prepare_read next)))

theorem callEdge {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (scene : AtSite c p s t 29) :
    ClosedStep c p 29 (wrapperEvent c 29) t (enterLeaf c.base t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 29 u
  have stable := scene.stable.trans (Stable.peers t writes (fun w member => (safe w member).1))
  have loaded := scene.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 29) := by
    simpa only [u, applyPeerWrites_regs] using scene.pc
  have atPC : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans pc
  have decode := e.profile m (stable.put .nextPC (sequential c.base 29) rfl)
  have target : sitePC c.base 29 + (-59940#21).signExtend 64 = callee c.base := call_target c.base
  have jump := MplexHeader.RISCV64.execute_call m (sitePC c.base 29) (sequential c.base 29)
    (-59940#21) atPC (read_put _ _ _) (target.symm ▸ e.leafTarget) decode.compressed
  rw [target] at jump
  have effect : (execute (siteAt 29).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC (callee c.base)) .x1 (sequential c.base 29)) := jump
  have atNext : (put (put m .nextPC (callee c.base)) .x1 (sequential c.base 29)).regs.get? .nextPC =
      some (callee c.base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ran := (e.ready stable loaded 29 pc).retire effect _ atNext
  simpa only [u, m, enterLeaf, prepare, put_peers] using ran

theorem exitEdge (e : Entry c p s) (last : AtSite c p s t 32)
    (link : t.regs.get? .x1 = some c.returnPC) :
    ClosedStep c p 32 (wrapperEvent c 32) t (returns c.base c.returnPC t) := by
  refine ⟨rfl, ?_⟩
  intro writes safe
  obtain ⟨stable, fetch⟩ := peerReady e last writes safe
  let m := prepare c.base 32 (applyPeerWrites t writes)
  have h : m.regs.get? .x1 = some c.returnPC := by
    unfold m
    rw [prepare_read (by decide), applyPeerWrites_regs, link]
  have profile := e.profile _ (stable.put .nextPC (sequential c.base 32) rfl)
  have ex : (execute (siteAt 32).scalar).run m =
      .ok (.Retire_Success ()) (put m .nextPC c.returnPC) := by
    have semantics := MplexHeader.RISCV64.execute_saved_return m c.returnPC
      (sequential c.base 32) h (read_put _ _ _) e.returnEven profile.compressed profile.noLandingPads
    exact semantics
  have ran := fetch.retire ex c.returnPC (read_put _ _ _)
  simpa only [m, returns, prepare, put_peers] using ran

end Libp2p.QEvDrop.RISCV64
