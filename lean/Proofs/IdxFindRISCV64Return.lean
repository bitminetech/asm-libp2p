import Proofs.IdxFindRISCV64Store

import Requirements.IdxFindRISCV64Equal

namespace Libp2p.IdxFind.RISCV64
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
    (silent : i.val ∉ [0, 2, 3, 5, 6, 7, 11, 16, 22, 23, 32]) (quiet : j.val ∉ [0, 2, 3, 5, 6, 7, 11, 16, 22, 23, 32]) :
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

theorem test12 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 12)
    {x : Address} (left : t.regs.get? .x17 = some x) :
    Prefix p base stop state query out q t [event base 12]
      (if x = 0#64 then jumpAdvanced base 12 t (sitePC base 31) else fallthrough base 12 t) := by
  have target : sitePC base 12 + sign_extend (m := 64) (62#13) = sitePC base 31 := by
    change base + 38#64 + 62#64 = base + 100#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 12 live.pc (.Regidx 17) (.Regidx 0) x 0#64 true 62 rfl
    (fun u regs => reg17 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 100 b.even (by decide))
  by_cases h : x = 0#64 <;> simpa [h] using run

theorem test17 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 17)
    {x y : Address} (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query out q t [event base 17]
      (if x ≠ y then jumpAdvanced base 17 t (sitePC base 27) else fallthrough base 17 t) := by
  have target : sitePC base 17 + sign_extend (m := 64) (34#13) = sitePC base 27 := by
    change base + 54#64 + 34#64 = base + 88#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 17 live.pc (.Regidx 5) (.Regidx 15) x y false 34 rfl
    (fun u regs => reg5 u _ (prep_read left regs (by decide)))
    (fun u regs => reg15 u _ (prep_read right regs (by decide)))
    target (evenOffset base 88 b.even (by decide))
  by_cases h : x ≠ y <;> simpa [h] using run

theorem test19 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 19)
    {x y : Address} (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query out q t [event base 19]
      (if x = y then jumpAdvanced base 19 t (sitePC base 32) else fallthrough base 19 t) := by
  have target : sitePC base 19 + sign_extend (m := 64) (42#13) = sitePC base 32 := by
    change base + 60#64 + 42#64 = base + 102#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 19 live.pc (.Regidx 6) (.Regidx 15) x y true 42 rfl
    (fun u regs => reg6 u _ (prep_read left regs (by decide)))
    (fun u regs => reg15 u _ (prep_read right regs (by decide)))
    target (evenOffset base 102 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test24 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 24)
    {x y : Address} (left : t.regs.get? .x7 = some x) (right : t.regs.get? .x10 = some y) :
    Prefix p base stop state query out q t [event base 24]
      (if x ≠ y then jumpAdvanced base 24 t (sitePC base 27) else fallthrough base 24 t) := by
  have target : sitePC base 24 + sign_extend (m := 64) (8#13) = sitePC base 27 := by
    change base + 80#64 + 8#64 = base + 88#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 24 live.pc (.Regidx 7) (.Regidx 10) x y false 8 rfl
    (fun u regs => reg7 u _ (prep_read left regs (by decide)))
    (fun u regs => reg10 u _ (prep_read right regs (by decide)))
    target (evenOffset base 88 b.even (by decide))
  by_cases h : x ≠ y <;> simpa [h] using run

theorem back26 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 26) :
    Prefix p base stop state query out q t [event base 26] (jumpAdvanced base 26 t (sitePC base 19)) := by
  have target : sitePC base 26 + sign_extend (m := 64) (-26#21) = sitePC base 19 := by
    change base + 86#64 + sign_extend (m := 64) (-26#21) = base + 60#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 26 live.pc (-26) rfl target
    (evenOffset base 60 b.even (by decide))

theorem back30 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 30) :
    Prefix p base stop state query out q t [event base 30] (jumpAdvanced base 30 t (sitePC base 9)) := by
  have target : sitePC base 30 + sign_extend (m := 64) (-70#21) = sitePC base 9 := by
    change base + 98#64 + sign_extend (m := 64) (-70#21) = base + 28#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 30 live.pc (-70) rfl target
    (evenOffset base 28 b.even (by decide))

end Libp2p.IdxFind.RISCV64
