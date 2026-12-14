import Proofs.IdxAddRISCV64Observations
import Proofs.IdxAddRISCV64Scalar

namespace Libp2p.IdxAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
open Libp2p.ShellRoom.RISCV64 (borrow)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem below_prefix {placement : Placement} {s t : Machine} {base state query output stop target : Address}
    {count : Nat}
    (boundary : Boundary placement s base state query output stop count)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC base i))
    (left right : regidx) (x y : Address) (immediate : BitVec 13)
    (encoded : (siteAt i).scalar = .BTYPE (immediate, right, left, .BLTU))
    (readLeft : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits left).run u = .ok x u)
    (readRight : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits right).run u = .ok y u)
    (targetPC : sitePC base i + sign_extend (m := 64) immediate = target)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    Prefix placement base stop state query output count t [siteObservation base i t]
      (if x.toNat < y.toNat then jumpAdvanced base i t target else fallthrough base i t) := by
  have execute (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe placement base state query output stop count w.1) :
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

theorem op14 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 14)
    {x : Address} (x15 : t.regs.get? .x15 = some x) :
    Prefix p base stop state query output count t [event base 14]
      (if x ≠ 0#64 then jumpAdvanced base 14 t (sitePC base 5) else fallthrough base 14 t) := by
  have dest : sitePC base 14 + sign_extend (m := 64) (-26#13) = sitePC base 5 := by
    change base + 38#64 + sign_extend (m := 64) (-26#13) = base + 12#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet base 14 t (by decide)]
  have run := branch_prefix b live.stable (live.image b.image) 14 live.pc
    (.Regidx 15) (.Regidx 0) x 0#64 false (-26) rfl
    (fun u regs => reg15 u _ (prep_read x15 regs (by decide)))
    (fun u _ => read_x0 u)
    dest (evenOffset base 12 b.even (by decide))
  simpa using run

theorem op19 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 19)
    {x : Address} (x15 : t.regs.get? .x15 = some x) :
    Prefix p base stop state query output count t [event base 19]
      (if x = 0#64 then jumpAdvanced base 19 t (sitePC base 24) else fallthrough base 19 t) := by
  have dest : sitePC base 19 + sign_extend (m := 64) (12#13) = sitePC base 24 := by
    change base + 52#64 + sign_extend (m := 64) (12#13) = base + 64#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet base 19 t (by decide)]
  have run := branch_prefix b live.stable (live.image b.image) 19 live.pc
    (.Regidx 15) (.Regidx 0) x 0#64 true (12) rfl
    (fun u regs => reg15 u _ (prep_read x15 regs (by decide)))
    (fun u _ => read_x0 u)
    dest (evenOffset base 64 b.even (by decide))
  simpa using run

theorem op21 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 21)
    {x y : Address} (x15 : t.regs.get? .x14 = some x) (y11 : t.regs.get? .x11 = some y) :
    Prefix p base stop state query output count t [event base 21]
      (if x.toNat < y.toNat then jumpAdvanced base 21 t (sitePC base 16) else fallthrough base 21 t) := by
  have dest : sitePC base 21 + sign_extend (m := 64) (-14#13) = sitePC base 16 := by
    change base + 56#64 + sign_extend (m := 64) (-14#13) = base + 42#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet base 21 t (by decide)]
  have run := below_prefix b live.stable (live.image b.image) 21 live.pc
    (.Regidx 14) (.Regidx 11) x y (-14) rfl
    (fun u regs => reg14 u _ (prep_read x15 regs (by decide)))
    (fun u regs => reg11 u _ (prep_read y11 regs (by decide)))
    dest (evenOffset base 42 b.even (by decide))
  exact run

theorem op23 {p : Placement} {s t : Machine} {base state query output stop : Address}
    {count : Nat} (b : Boundary p s base state query output stop count) (live : Live p s base t 23)
    :
    Prefix p base stop state query output count t [event base 23]
      (jumpAdvanced base 23 t (sitePC base 16)) := by
  have dest : sitePC base 23 + sign_extend (m := 64) (-20#21) = sitePC base 16 := by
    change base + 62#64 + sign_extend (m := 64) (-20#21) = base + 42#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet base 23 t (by decide)]
  exact jump_prefix b live.stable (live.image b.image) 23 live.pc (-20) rfl dest (evenOffset base 42 b.even (by decide))

theorem op18 {p : Placement} {s t : Machine} {base state query output stop ptr : Address}
    {count : Nat} (entry : Boundary p s base state query output stop count)
    (live : Live p s base t 18) (pointer : t.regs.get? .x16 = some ptr)
    (loan : Borrowed state query count ptr 4) (aligned : ptr.toNat % 4 = 0) :
    Prefix p base stop state query output count t [event base 18 (some (ptr,4))]
      (writeAdvanced base 18 t .x15 ((mappedBytes (p.view s) ptr 4).setWidth 64)) := by
  rw [← observe18 _ _ _ pointer]
  apply write_prefix entry live.stable (live.image entry.image) 18 live.pc .x15 _ (by decide)
  intro writes safe
  let u := prepared base 18 (applyPeerWrites t writes)
  have ready : Stable p s u :=
    ((local_context live.stable (live.image entry.image) writes safe).1).put .nextPC _ rfl
  have regs := prepared_regs_peers base 18 t writes
  have grant := cell_for_boundary entry ready loan aligned
    (reg16 u _ (prep_read pointer regs (by decide))) (BitVec.add_zero _)
  change (vmem_read (.Regidx 16) 0#64 4 (.Load .Data) false false false).run u =
    .ok (.Ok (mappedBytes (p.view (applyPeerWrites t writes)) ptr 4)) u at grant
  have eq : p.view t = p.view s := by simp only [Placement.view, live.same]
  rw [mappedBytes_peers p t ptr 4 writes (fun w h => (safe w h).2.2.1 _ _ loan), eq] at grant
  exact loadCell _ _ _ grant (put15 _ _)

end Libp2p.IdxAdd.RISCV64
