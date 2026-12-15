import Proofs.PromiseKeepRISCV64Observations
import Proofs.PromiseKeepRISCV64Store

import Requirements.PromiseKeepRISCV64Equal

namespace Libp2p.PromiseKeep.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)

theorem stored_memory {p : Placement} {t u : Machine} (i : Fin 26)
    (base output word : Address) (mem : t.mem = u.mem) :
    (stored i base (p.physical output) word t).mem = (store p u output word).mem :=
  patchWord_mem_congr (prepared base i t) u _ _ mem

theorem finish {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q)
    (i j : Fin 26) (live : Live p s base t i) (imm : BitVec 12)
    (load : (siteAt i).scalar = .ITYPE (imm,.Regidx 0,.Regidx 10,.ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (ret : (siteAt j).scalar = .JALR (0,.Regidx 1,.Regidx 0))
    (silent : i.val ∉ [2, 4, 6, 13, 14, 20]) (quiet : j.val ∉ [2, 4, 6, 13, 14, 20]) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query stop q) t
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

theorem Live.jumped {p : Placement} {s t : Machine} {base : Address} {i j : Fin 26}
    (l : Live p s base t i) : Live p s base (jumpAdvanced base i t (sitePC base j)) j :=
  ⟨stable_jump l.stable, l.image, pc_jumped _ _ _ _⟩

theorem Live.fallen {p : Placement} {s t : Machine} {base : Address} {i j : Fin 26}
    (l : Live p s base t i) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (fallthrough base i t) j := by
  refine ⟨stable_fallthrough l.stable, l.image, ?_⟩
  rw [pc_fallen, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem test3 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 3)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query q t [event base 3]
      (if x = 0#64 then jumpAdvanced base 3 t (sitePC base 24) else fallthrough base 3 t) := by
  have target : sitePC base 3 + sign_extend (m := 64) (64#13) = sitePC base 24 := by
    change base + 8#64 + 64#64 = base + 72#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 3 live.pc (.Regidx 13) (.Regidx 0) x 0 true 64 rfl
    (fun u regs => reg13 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 72 b.even (by decide))
  simpa using run

theorem test5 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 5)
    {x y : Address} (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x14 = some y) :
    Prefix p base stop state query q t [event base 5]
      (if x = y then jumpAdvanced base 5 t (sitePC base 21) else fallthrough base 5 t) := by
  have target : sitePC base 5 + sign_extend (m := 64) (52#13) = sitePC base 21 := by
    change base + 12#64 + 52#64 = base + 64#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 5 live.pc (.Regidx 15) (.Regidx 14) x y true 52 rfl
    (fun u regs => reg15 u _ (prep_read left regs (by decide)))
    (fun u regs => reg14 u _ (prep_read right regs (by decide)))
    target (evenOffset base 64 b.even (by decide))
  simpa using run

theorem test7 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 7)
    {x y : Address} (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query q t [event base 7]
      (if x ≠ y then jumpAdvanced base 7 t (sitePC base 21) else fallthrough base 7 t) := by
  have target : sitePC base 7 + sign_extend (m := 64) (46#13) = sitePC base 21 := by
    change base + 18#64 + 46#64 = base + 64#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 7 live.pc (.Regidx 15) (.Regidx 12) x y false 46 rfl
    (fun u regs => reg15 u _ (prep_read left regs (by decide)))
    (fun u regs => reg12 u _ (prep_read right regs (by decide)))
    target (evenOffset base 64 b.even (by decide))
  simpa using run

theorem test10 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 10)
    {x y : Address} (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x12 = some y) :
    Prefix p base stop state query q t [event base 10]
      (if x = y then jumpAdvanced base 10 t (sitePC base 19) else fallthrough base 10 t) := by
  have target : sitePC base 10 + sign_extend (m := 64) (32#13) = sitePC base 19 := by
    change base + 26#64 + 32#64 = base + 58#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 10 live.pc (.Regidx 15) (.Regidx 12) x y true 32 rfl
    (fun u regs => reg15 u _ (prep_read left regs (by decide)))
    (fun u regs => reg12 u _ (prep_read right regs (by decide)))
    target (evenOffset base 58 b.even (by decide))
  simpa using run

theorem test19 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 19)
    {x : Address} (left : t.regs.get? .x16 = some x) :
    Prefix p base stop state query q t [event base 19]
      (if x ≠ 0#64 then jumpAdvanced base 19 t (sitePC base 21) else fallthrough base 19 t) := by
  have target : sitePC base 19 + sign_extend (m := 64) (6#13) = sitePC base 21 := by
    change base + 58#64 + 6#64 = base + 64#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 19 live.pc (.Regidx 16) (.Regidx 0) x 0 false 6 rfl
    (fun u regs => reg16 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 64 b.even (by decide))
  simpa using run

theorem back18 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 18) :
    Prefix p base stop state query q t [event base 18] (jumpAdvanced base 18 t (sitePC base 10)) := by
  have target : sitePC base 18 + sign_extend (m := 64) (-30#21) = sitePC base 10 := by
    change base + 56#64 + sign_extend (m := 64) (-30#21) = base + 26#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 18 live.pc (-30) rfl target
    (evenOffset base 26 b.even (by decide))

theorem back23 {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 23) :
    Prefix p base stop state query q t [event base 23] (jumpAdvanced base 23 t (sitePC base 3)) := by
  have target : sitePC base 23 + sign_extend (m := 64) (-62#21) = sitePC base 3 := by
    change base + 70#64 + sign_extend (m := 64) (-62#21) = base + 8#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 23 live.pc (-62) rfl target
    (evenOffset base 8 b.even (by decide))

end Libp2p.PromiseKeep.RISCV64
