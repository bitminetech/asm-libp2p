import Proofs.SlotRISCV64Steps
import Proofs.MuxRstRISCV64Steps
import Proofs.BehaviourPenaltyRISCV64Retire
import Proofs.OnStreamCloseRISCV64Return
import Proofs.IdLessRISCV64Support
import Proofs.OnStreamCloseRISCV64Observations
import Proofs.OnStreamCloseRISCV64Scalar

namespace Libp2p.OnStreamClose.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

theorem op1 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 1)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query out q t [event base 1]
      (writeAdvanced base 1 t .x15 (x <<< (32 : Nat))) := by
  rw [← observe_quiet base 1 t (by decide)]
  apply write_prefix b live.stable live.image 1 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 1 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 1 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  exact Slot.RISCV64.execute_slli m _ (.Regidx 14) (.Regidx 15) x l (put15 m _)

theorem op2 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 2)
    {x : Address} (left : t.regs.get? .x15 = some x) :
    Prefix p base stop state query out q t [event base 2]
      (writeAdvanced base 2 t .x15 (Slot.high32 x)) := by
  rw [← observe_quiet base 2 t (by decide)]
  apply write_prefix b live.stable live.image 2 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 2 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 2 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  exact Slot.RISCV64.execute_srli m _ (.Regidx 15) (.Regidx 15) x l (put15 m _)

theorem op6 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 6)
    {x y : Address} (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query out q t [event base 6]
      (writeAdvanced base 6 t .x15 (x * y)) := by
  rw [← observe_quiet base 6 t (by decide)]
  apply write_prefix b live.stable live.image 6 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 6 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 6 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  have h := reg16 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_multiply m (.Regidx 15) (.Regidx 16) (.Regidx 15) x y _ l h (put15 m _)

theorem op8 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 8)
    {x y : Address} (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query out q t [event base 8]
      (writeAdvanced base 8 t .x15 (x + y)) := by
  rw [← observe_quiet base 8 t (by decide)]
  apply write_prefix b live.stable live.image 8 live.pc .x15 _ (by decide)
  intro writes _
  let m := prepared base 8 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 8 t writes
  have l := reg15 m _ (prep_read left regs (by decide))
  have h := reg16 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 15) (.Regidx 16) (.Regidx 15) x y _ l h (put15 m _)

theorem op9 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 9)
    {x y : Address} (left : t.regs.get? .x10 = some x) (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query out q t [event base 9]
      (writeAdvanced base 9 t .x7 (x + y)) := by
  rw [← observe_quiet base 9 t (by decide)]
  apply write_prefix b live.stable live.image 9 live.pc .x7 _ (by decide)
  intro writes _
  let m := prepared base 9 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 9 t writes
  have l := reg10 m _ (prep_read left regs (by decide))
  have h := reg15 m _ (prep_read right regs (by decide))
  exact ShellSize.RISCV64.execute_add m (.Regidx 10) (.Regidx 15) (.Regidx 7) x y _ l h (put7 m _)

theorem op11 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 11)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 11]
      (writeAdvanced base 11 t .x5 (x <<< (32 : Nat))) := by
  rw [← observe_quiet base 11 t (by decide)]
  apply write_prefix b live.stable live.image 11 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 11 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 11 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact Slot.RISCV64.execute_slli m _ (.Regidx 28) (.Regidx 5) x l (put5 m _)

theorem op12 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 12)
    {x : Address} (left : t.regs.get? .x5 = some x) :
    Prefix p base stop state query out q t [event base 12]
      (writeAdvanced base 12 t .x5 (Slot.high32 x)) := by
  rw [← observe_quiet base 12 t (by decide)]
  apply write_prefix b live.stable live.image 12 live.pc .x5 _ (by decide)
  intro writes _
  let m := prepared base 12 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 12 t writes
  have l := reg5 m _ (prep_read left regs (by decide))
  exact Slot.RISCV64.execute_srli m _ (.Regidx 5) (.Regidx 5) x l (put5 m _)

theorem op13 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 13)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query out q t [event base 13]
      (writeAdvanced base 13 t .x14 (Slot.high32 x)) := by
  rw [← observe_quiet base 13 t (by decide)]
  apply write_prefix b live.stable live.image 13 live.pc .x14 _ (by decide)
  intro writes _
  let m := prepared base 13 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 13 t writes
  have l := reg14 m _ (prep_read left regs (by decide))
  exact Slot.RISCV64.execute_srli m _ (.Regidx 14) (.Regidx 14) x l (put14 m _)

theorem op15 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 15)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 15]
      (writeAdvanced base 15 t .x28 (Slot.high32 x)) := by
  rw [← observe_quiet base 15 t (by decide)]
  apply write_prefix b live.stable live.image 15 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 15 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 15 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact Slot.RISCV64.execute_srli m _ (.Regidx 28) (.Regidx 28) x l (put28 m _)

theorem op21 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 21)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 21]
      (writeAdvanced base 21 t .x29 (x &&& 128#64)) := by
  rw [← observe_quiet base 21 t (by decide)]
  apply write_prefix b live.stable live.image 21 live.pc .x29 _ (by decide)
  intro writes _
  let m := prepared base 21 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 21 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact ShellSize.RISCV64.execute_andi m _ (.Regidx 28) (.Regidx 29) 128 x l (put29 m _)

theorem op23 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 23)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 23]
      (writeAdvanced base 23 t .x28 (x ||| 8#64)) := by
  rw [← observe_quiet base 23 t (by decide)]
  apply write_prefix b live.stable live.image 23 live.pc .x28 _ (by decide)
  intro writes _
  let m := prepared base 23 (applyPeerWrites t writes)
  have regs := prepared_regs_peers base 23 t writes
  have l := reg28 m _ (prep_read left regs (by decide))
  exact BehaviourPenalty.RISCV64.execute_ori m _ (.Regidx 28) (.Regidx 28) 8 x l (put28 m _)

theorem bounds_prefix {placement : Placement} {s t : Machine} {base state query out stop target : Address}
    {q : Request}
    (boundary : Boundary placement s base state query out stop q)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 27) (pc : t.regs.get? .PC = some (sitePC base i))
    (left right : regidx) (x y : Address) (immediate : BitVec 13)
    (encoded : (siteAt i).scalar = .BTYPE (immediate, right, left, .BGEU))
    (readLeft : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits left).run u = .ok x u)
    (readRight : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits right).run u = .ok y u)
    (targetPC : sitePC base i + sign_extend (m := 64) immediate = target)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    Prefix placement base stop state query out q t [siteObservation base i t]
      (if x.toNat < y.toNat then fallthrough base i t else jumpAdvanced base i t target) := by
  have execute (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe placement base state query out stop q w.1) :
      let u := prepared base i (applyPeerWrites t writes)
      (executeScalar (siteAt i).scalar).run u =
        .ok (.Retire_Success ()) (if x.toNat < y.toNat then u else put u .nextPC target) := by
    let u := prepared base i (applyPeerWrites t writes)
    have preserved := prepared_regs_peers base i t writes
    have ready : Stable placement s u :=
      ((local_context stable image writes safe).1).put .nextPC _ rfl
    have here : u.regs.get? .PC = some (sitePC base i) := by
      rw [show u.regs = _ from preserved, prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact pc
    rw [encoded]
    exact MuxRst.RISCV64.execute_bgeu u (sitePC base i) x y left right immediate target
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

theorem test4 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 4)
    {x y : Address} (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query out q t [event base 4]
      (if x < y then fallthrough base 4 t else jumpAdvanced base 4 t (sitePC base 25)) := by
  have target : sitePC base 4 + sign_extend (m := 64) (78#13) = sitePC base 25 := by
    change base + 12#64 + 78#64 = base + 90#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := bounds_prefix b live.stable live.image 4 live.pc
    (.Regidx 15) (.Regidx 16) x y 78 rfl
    (fun u regs => reg15 u _ (prep_read left regs (by decide)))
    (fun u regs => reg16 u _ (prep_read right regs (by decide)))
    target (evenOffset base 90 b.even (by decide))
  simpa only [BitVec.lt_def] using run

theorem test14 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 14)
    {x y : Address} (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state query out q t [event base 14]
      (if x ≠ y then jumpAdvanced base 14 t (sitePC base 25) else fallthrough base 14 t) := by
  have target : sitePC base 14 + sign_extend (m := 64) (42#13) = sitePC base 25 := by
    change base + 48#64 + 42#64 = base + 90#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 14 live.pc
    (.Regidx 5) (.Regidx 14) x y false 42 rfl
    (fun u regs => reg5 u _ (prep_read left regs (by decide)))
    (fun u regs => reg14 u _ (prep_read right regs (by decide)))
    target (evenOffset base 90 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test16 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 16)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 16]
      (if x = 0#64 then jumpAdvanced base 16 t (sitePC base 25) else fallthrough base 16 t) := by
  have target : sitePC base 16 + sign_extend (m := 64) (34#13) = sitePC base 25 := by
    change base + 56#64 + 34#64 = base + 90#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 16 live.pc
    (.Regidx 28) (.Regidx 0) x 0#64 true 34 rfl
    (fun u regs => reg28 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 90 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem test19 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 19)
    {x y : Address} (left : t.regs.get? .x28 = some x) (right : t.regs.get? .x29 = some y) :
    Prefix p base stop state query out q t [event base 19]
      (if x ≠ y then jumpAdvanced base 19 t (sitePC base 25) else fallthrough base 19 t) := by
  have target : sitePC base 19 + sign_extend (m := 64) (24#13) = sitePC base 25 := by
    change base + 66#64 + 24#64 = base + 90#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 19 live.pc
    (.Regidx 28) (.Regidx 29) x y false 24 rfl
    (fun u regs => reg28 u _ (prep_read left regs (by decide)))
    (fun u regs => reg29 u _ (prep_read right regs (by decide)))
    target (evenOffset base 90 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test22 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 22)
    {x : Address} (left : t.regs.get? .x29 = some x) :
    Prefix p base stop state query out q t [event base 22]
      (if x = 0#64 then jumpAdvanced base 22 t (sitePC base 25) else fallthrough base 22 t) := by
  have target : sitePC base 22 + sign_extend (m := 64) (12#13) = sitePC base 25 := by
    change base + 78#64 + 12#64 = base + 90#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 22 live.pc
    (.Regidx 29) (.Regidx 0) x 0#64 true 12 rfl
    (fun u regs => reg29 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 90 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

end Libp2p.OnStreamClose.RISCV64
