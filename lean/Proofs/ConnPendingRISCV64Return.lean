import Proofs.ConnPendingRISCV64Store

import Requirements.ConnPendingRISCV64Equal

namespace Libp2p.ConnPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)

theorem stored_memory {p : Placement} {t u : Machine} (i : Fin 35)
    (base output word : Address) (mem : t.mem = u.mem) :
    (stored i base (p.physical output) word t).mem = (store p u output word).mem :=
  patchWord_mem_congr (prepared base i t) u _ _ mem

theorem finish {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (i j : Fin 35) (live : Live p s base t i) (imm : BitVec 12)
    (load : (siteAt i).scalar = .ITYPE (imm,.Regidx 0,.Regidx 10,.ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (ret : (siteAt j).scalar = .JALR (0,.Regidx 1,.Regidx 0))
    (silent : i.val ∉ [0, 1, 3, 5, 14, 19, 22, 24, 27, 29, 32]) (quiet : j.val ∉ [0, 1, 3, 5, 14, 19, 22, 24, 27, 29, 32]) :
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

theorem Live.jumped {p : Placement} {s t : Machine} {base : Address} {i j : Fin 35}
    (l : Live p s base t i) : Live p s base (jumpAdvanced base i t (sitePC base j)) j :=
  ⟨stable_jump l.stable, l.image, pc_jumped _ _ _ _⟩

theorem Live.fallen {p : Placement} {s t : Machine} {base : Address} {i j : Fin 35}
    (l : Live p s base t i) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (fallthrough base i t) j := by
  refine ⟨stable_fallthrough l.stable, l.image, ?_⟩
  rw [pc_fallen, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem test4 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 4)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 4]
      (if x ≠ 0#64 then jumpAdvanced base 4 t (sitePC base 32) else fallthrough base 4 t) := by
  have target : sitePC base 4 + sign_extend (m := 64) (102#13) = sitePC base 32 := by
    change base + 14#64 + 102#64 = base + 116#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 4 live.pc (.Regidx 28) (.Regidx 0) x 0#64 false 102 rfl
    (fun u regs => reg28 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 116 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem test6 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 6)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 6]
      (if x ≠ 0#64 then jumpAdvanced base 6 t (sitePC base 32) else fallthrough base 6 t) := by
  have target : sitePC base 6 + sign_extend (m := 64) (94#13) = sitePC base 32 := by
    change base + 22#64 + 94#64 = base + 116#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 6 live.pc (.Regidx 28) (.Regidx 0) x 0#64 false 94 rfl
    (fun u regs => reg28 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 116 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem test10 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 10)
    {x y : Address} (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x5 = some y) :
    Prefix p base stop state query out q t [event base 10]
      (if x = y then jumpAdvanced base 10 t (sitePC base 31) else fallthrough base 10 t) := by
  have target : sitePC base 10 + sign_extend (m := 64) (80#13) = sitePC base 31 := by
    change base + 34#64 + 80#64 = base + 114#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 10 live.pc (.Regidx 14) (.Regidx 5) x y true 80 rfl
    (fun u regs => reg14 u _ (prep_read left regs (by decide)))
    (fun u regs => reg5 u _ (prep_read right regs (by decide)))
    target (evenOffset base 114 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test16 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 16)
    {x : Address} (left : t.regs.get? .x29 = some x) :
    Prefix p base stop state query out q t [event base 16]
      (if x ≠ 0#64 then jumpAdvanced base 16 t (sitePC base 32) else fallthrough base 16 t) := by
  have target : sitePC base 16 + sign_extend (m := 64) (60#13) = sitePC base 32 := by
    change base + 56#64 + 60#64 = base + 116#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 16 live.pc (.Regidx 29) (.Regidx 0) x 0#64 false 60 rfl
    (fun u regs => reg29 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 116 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem test18 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 18)
    {x y : Address} (left : t.regs.get? .x29 = some x) (right : t.regs.get? .x16 = some y) :
    Prefix p base stop state query out q t [event base 18]
      (if x = y then jumpAdvanced base 18 t (sitePC base 32) else fallthrough base 18 t) := by
  have target : sitePC base 18 + sign_extend (m := 64) (52#13) = sitePC base 32 := by
    change base + 64#64 + 52#64 = base + 116#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 18 live.pc (.Regidx 29) (.Regidx 16) x y true 52 rfl
    (fun u regs => reg29 u _ (prep_read left regs (by decide)))
    (fun u regs => reg16 u _ (prep_read right regs (by decide)))
    target (evenOffset base 116 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test21 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 21)
    {x : Address} (left : t.regs.get? .x29 = some x) :
    Prefix p base stop state query out q t [event base 21]
      (if x ≠ 0#64 then jumpAdvanced base 21 t (sitePC base 32) else fallthrough base 21 t) := by
  have target : sitePC base 21 + sign_extend (m := 64) (40#13) = sitePC base 32 := by
    change base + 76#64 + 40#64 = base + 116#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 21 live.pc (.Regidx 29) (.Regidx 0) x 0#64 false 40 rfl
    (fun u regs => reg29 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 116 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem test23 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 23)
    {x y : Address} (left : t.regs.get? .x28 = some x) (right : t.regs.get? .x5 = some y) :
    Prefix p base stop state query out q t [event base 23]
      (if x = y then jumpAdvanced base 23 t (sitePC base 29) else fallthrough base 23 t) := by
  have target : sitePC base 23 + sign_extend (m := 64) (24#13) = sitePC base 29 := by
    change base + 84#64 + 24#64 = base + 108#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 23 live.pc (.Regidx 28) (.Regidx 5) x y true 24 rfl
    (fun u regs => reg28 u _ (prep_read left regs (by decide)))
    (fun u regs => reg5 u _ (prep_read right regs (by decide)))
    target (evenOffset base 108 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test26 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 26)
    {x : Address} (left : t.regs.get? .x29 = some x) :
    Prefix p base stop state query out q t [event base 26]
      (if x = 0#64 then jumpAdvanced base 26 t (sitePC base 32) else fallthrough base 26 t) := by
  have target : sitePC base 26 + sign_extend (m := 64) (20#13) = sitePC base 32 := by
    change base + 96#64 + 20#64 = base + 116#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 26 live.pc (.Regidx 29) (.Regidx 0) x 0#64 true 20 rfl
    (fun u regs => reg29 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 116 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem test28 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 28)
    {x : Address} (left : t.regs.get? .x28 = some x) :
    Prefix p base stop state query out q t [event base 28]
      (if x ≠ 0#64 then jumpAdvanced base 28 t (sitePC base 32) else fallthrough base 28 t) := by
  have target : sitePC base 28 + sign_extend (m := 64) (12#13) = sitePC base 32 := by
    change base + 104#64 + 12#64 = base + 116#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 28 live.pc (.Regidx 28) (.Regidx 0) x 0#64 false 12 rfl
    (fun u regs => reg28 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 116 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem back {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 30) :
    Prefix p base stop state query out q t [event base 30] (jumpAdvanced base 30 t (sitePC base 10)) := by
  have target : sitePC base 30 + sign_extend (m := 64) (-78#21) = sitePC base 10 := by
    change base + 112#64 + sign_extend (m := 64) (-78#21) = base + 34#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 30 live.pc (-78) rfl target
    (evenOffset base 34 b.even (by decide))

end Libp2p.ConnPending.RISCV64
