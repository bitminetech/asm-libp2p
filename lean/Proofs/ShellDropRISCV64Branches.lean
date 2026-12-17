import Proofs.ShellDropRISCV64Observations
import Proofs.ShellDropRISCV64Scalar

namespace Libp2p.ShellDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open ShellConnEvent
variable {err : Address} {l : Lease}

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellRoom.RISCV64 (borrow)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem below_prefix {placement : Placement} {s t : Machine} {base state query stop target : Address}
    {q : Request}
    (boundary : Boundary placement s base state query err stop q l)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 29) (pc : t.regs.get? .PC = some (sitePC base i))
    (left right : regidx) (x y : Address) (immediate : BitVec 13)
    (encoded : (siteAt i).scalar = .BTYPE (immediate, right, left, .BLTU))
    (readLeft : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits left).run u = .ok x u)
    (readRight : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits right).run u = .ok y u)
    (targetPC : sitePC base i + sign_extend (m := 64) immediate = target)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    Prefix placement base stop state query err q t [siteObservation base i t]
      (if x.toNat < y.toNat then jumpAdvanced base i t target else fallthrough base i t) := by
  have execute (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe placement base state query err stop q w.1) :
      let u := prepared base i (applyPeerWrites t writes)
      (executeScalar (siteAt i).scalar).run u =
        .ok (.Retire_Success ()) (if x.toNat < y.toNat then put u .nextPC target else u) := by
    let u := prepared base i (applyPeerWrites t writes)
    have preserved := prepared_regs_peers base i t writes
    have ready : Stable placement s u :=
      ((local_context stable image writes safe).1).put .nextPC _ rfl
    have here : u.regs.get? .PC = some (sitePC base i) := by
      rw [show u.regs = _ from preserved, prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact pc
    rw [encoded]
    exact ShellSize.RISCV64.execute_bltu u (sitePC base i) x y left right immediate target
      here (readLeft u preserved) (readRight u preserved) targetPC targetEven (boundary.profile _ ready).1
  by_cases taken : x.toNat < y.toNat
  · rw [if_pos taken]
    apply instruction_prefix boundary stable image i pc ?_ (read_put _ _ _)
    intro writes allowed
    have run := execute writes allowed
    dsimp only at run
    rw [if_pos taken] at run
    simpa only [prepared, put_peers] using run
  · rw [if_neg taken]
    apply instruction_prefix boundary stable image i pc ?_ (read_put _ _ _)
    intro writes allowed
    have run := execute writes allowed
    dsimp only at run
    rw [if_neg taken] at run
    simpa only [prepared, put_peers] using run


end Libp2p.ShellDrop.RISCV64
