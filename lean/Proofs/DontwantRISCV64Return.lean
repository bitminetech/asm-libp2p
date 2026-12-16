import Proofs.MuxRstRISCV64Steps
import Proofs.DontwantRISCV64Store

import Requirements.DontwantRISCV64Equal

namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)

theorem stored_memory {p : Placement} {t u : Machine} (i : Fin 36)
    (base output word : Address) (mem : t.mem = u.mem) :
    (stored i base (p.physical output) word t).mem = (store p u output word).mem :=
  patchWord_mem_congr (prepared base i t) u _ _ mem

theorem finish {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (i j : Fin 36) (live : Live p s base t i) (imm : BitVec 12)
    (load : (siteAt i).scalar = .ITYPE (imm,.Regidx 0,.Regidx 10,.ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (ret : (siteAt j).scalar = .JALR (0,.Regidx 1,.Regidx 0))
    (silent : i.val ∉ [0, 1, 3, 8, 10, 11, 13, 15, 22, 23, 33]) (quiet : j.val ∉ [0, 1, 3, 8, 10, 11, 13, 15, 22, 23, 33]) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q) t
      [event base i,event base j] final ∧ Stable p s final ∧
      final.regs.get? .x10 = some (sign_extend (m := 64) imm) ∧ final.mem = t.mem := by
  let v := sign_extend (m := 64) imm
  let u := writeAdvanced base i t .x10 v
  have h := constant_prefix b live.stable live.image i live.pc (.Regidx 10) .x10 (by decide)
    rfl imm load put10
  have l : Live p s base u j := live.written .x10 _ rfl next
  have r := return_prefix b j ret l.stable l.image l.pc
  rw [observe_quiet _ _ _ silent] at h
  rw [observe_quiet _ _ _ quiet] at r
  refine ⟨jumpAdvanced base j u stop, h _ _ (r _ _ (.done _ (pc_jumped _ _ _ _))),
    stable_jump l.stable, ?_, rfl⟩
  rw [reg_jumped _ _ _ _ _ (by decide) (by decide)]
  exact read_written_same _ _ _ _ _ (by decide)

theorem Live.jumped {p : Placement} {s t : Machine} {base : Address} {i j : Fin 36}
    (l : Live p s base t i) : Live p s base (jumpAdvanced base i t (sitePC base j)) j :=
  ⟨stable_jump l.stable, l.image, pc_jumped _ _ _ _⟩

theorem Live.fallen {p : Placement} {s t : Machine} {base : Address} {i j : Fin 36}
    (l : Live p s base t i) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (fallthrough base i t) j := by
  refine ⟨stable_fallthrough l.stable, l.image, ?_⟩
  rw [pc_fallen, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem ge_prefix {placement : Placement} {s t : Machine} {base state query out stop target : Address}
    {q : Request}
    (boundary : Boundary placement s base state query out stop q)
    (stable : Stable placement s t) (image : ImageMapped (placement.view t) base)
    (i : Fin 36) (pc : t.regs.get? .PC = some (sitePC base i))
    (left right : regidx) (x y : Address) (immediate : BitVec 13)
    (encoded : (siteAt i).scalar = .BTYPE (immediate, right, left, .BGEU))
    (readLeft : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits left).run u = .ok x u)
    (readRight : ∀ u : Machine, u.regs = (prepared base i t).regs → (rX_bits right).run u = .ok y u)
    (targetPC : sitePC base i + sign_extend (m := 64) immediate = target)
    (targetEven : Sail.BitVec.access target 0 = 0#1) :
    Prefix placement base stop state query out q t [siteObservation base i t]
      (if ¬(x.toNat < y.toNat) then jumpAdvanced base i t target else fallthrough base i t) := by
  have execute (writes : List (Address × BitVec 8))
      (safe : ∀ w ∈ writes, PeerSafe placement base state query out stop q w.1) :
      let u := prepared base i (applyPeerWrites t writes)
      (executeScalar (siteAt i).scalar).run u =
        .ok (.Retire_Success ()) (if ¬(x.toNat < y.toNat) then put u .nextPC target else u) := by
    let u := prepared base i (applyPeerWrites t writes)
    have preserved := prepared_regs_peers base i t writes
    have ready : Stable placement s u :=
      ((local_context stable image writes safe).1).put .nextPC _ rfl
    have here : u.regs.get? .PC = some (sitePC base i) := by
      rw [show u.regs = _ from preserved, prepared, read_put_other _ _ _ _ (by decide : Register.PC ≠ Register.nextPC)]
      exact pc
    rw [encoded]
    have ok := MuxRst.RISCV64.execute_bgeu u (sitePC base i) x y left right immediate target
      here (readLeft u preserved) (readRight u preserved) targetPC targetEven (boundary.profile _ ready).1
    simpa only [ite_not] using ok
  by_cases taken : ¬(x.toNat < y.toNat)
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

theorem test12 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 12)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 12]
      (if x = 0#64 then jumpAdvanced base 12 t (sitePC base 30) else fallthrough base 12 t) := by
  have target : sitePC base 12 + sign_extend (m := 64) (62#13) = sitePC base 30 := by
    change base + 38#64 + 62#64 = base + 100#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 12 live.pc (.Regidx 28) (.Regidx 0) x 0#64 true 62 rfl
    (fun u regs => reg28 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 100 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem test14 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 14)
    {x y : Address} (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query out q t [event base 14]
      (if x ≠ y then jumpAdvanced base 14 t (sitePC base 27) else fallthrough base 14 t) := by
  have target : sitePC base 14 + sign_extend (m := 64) (46#13) = sitePC base 27 := by
    change base + 46#64 + 46#64 = base + 92#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 14 live.pc (.Regidx 5) (.Regidx 15) x y false 46 rfl
    (fun u regs => reg5 u _ (prep_read left regs (by decide)))
    (fun u regs => reg15 u _ (prep_read right regs (by decide)))
    target (evenOffset base 92 b.even (by decide))
  by_cases h : x ≠ y <;> simpa [h] using run

theorem test17 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 17)
    {x y : Address} (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x31 = some y) :
    Prefix p base stop state query out q t [event base 17]
      (if ¬(x < y) then jumpAdvanced base 17 t (sitePC base 27) else fallthrough base 17 t) := by
  have target : sitePC base 17 + sign_extend (m := 64) (34#13) = sitePC base 27 := by
    change base + 58#64 + 34#64 = base + 92#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := ge_prefix b live.stable live.image 17 live.pc (.Regidx 5) (.Regidx 31) x y 34 rfl
    (fun u regs => reg5 u _ (prep_read left regs (by decide)))
    (fun u regs => reg31 u _ (prep_read right regs (by decide)))
    target (evenOffset base 92 b.even (by decide))
  simpa only [BitVec.lt_def] using run

theorem test19 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 19)
    {x y : Address} (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query out q t [event base 19]
      (if x = y then jumpAdvanced base 19 t (sitePC base 32) else fallthrough base 19 t) := by
  have target : sitePC base 19 + sign_extend (m := 64) (40#13) = sitePC base 32 := by
    change base + 64#64 + 40#64 = base + 104#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 19 live.pc (.Regidx 6) (.Regidx 15) x y true 40 rfl
    (fun u regs => reg6 u _ (prep_read left regs (by decide)))
    (fun u regs => reg15 u _ (prep_read right regs (by decide)))
    target (evenOffset base 104 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test24 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 24)
    {x y : Address} (left : t.regs.get? .x7 = some x) (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query out q t [event base 24]
      (if x ≠ y then jumpAdvanced base 24 t (sitePC base 27) else fallthrough base 24 t) := by
  have target : sitePC base 24 + sign_extend (m := 64) (8#13) = sitePC base 27 := by
    change base + 84#64 + 8#64 = base + 92#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 24 live.pc (.Regidx 7) (.Regidx 10) x y false 8 rfl
    (fun u regs => reg7 u _ (prep_read left regs (by decide)))
    (fun u regs => reg10 u _ (prep_read right regs (by decide)))
    target (evenOffset base 92 b.even (by decide))
  by_cases h : x ≠ y <;> simpa [h] using run

theorem back26 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 26) :
    Prefix p base stop state query out q t [event base 26] (jumpAdvanced base 26 t (sitePC base 19)) := by
  have target : sitePC base 26 + sign_extend (m := 64) (-26#21) = sitePC base 19 := by
    change base + 90#64 + sign_extend (m := 64) (-26#21) = base + 64#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 26 live.pc (-26) rfl target
    (evenOffset base 64 b.even (by decide))

theorem back29 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 29) :
    Prefix p base stop state query out q t [event base 29] (jumpAdvanced base 29 t (sitePC base 12)) := by
  have target : sitePC base 29 + sign_extend (m := 64) (-60#21) = sitePC base 12 := by
    change base + 98#64 + sign_extend (m := 64) (-60#21) = base + 38#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 29 live.pc (-60) rfl target
    (evenOffset base 38 b.even (by decide))

theorem back31 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 31) :
    Prefix p base stop state query out q t [event base 31] (jumpAdvanced base 31 t (sitePC base 33)) := by
  have target : sitePC base 31 + sign_extend (m := 64) (4#21) = sitePC base 33 := by
    change base + 102#64 + sign_extend (m := 64) (4#21) = base + 106#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 31 live.pc (4) rfl target
    (evenOffset base 106 b.even (by decide))

end Libp2p.Dontwant.RISCV64
