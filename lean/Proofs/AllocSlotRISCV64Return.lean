import Proofs.AllocSlotRISCV64Observations
import Proofs.AllocSlotRISCV64Store

import Requirements.AllocSlotRISCV64Equal

namespace Libp2p.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)

theorem stored_memory {p : Placement} {t u : Machine} (i : Fin 25)
    (base output word : Address) (mem : t.mem = u.mem) :
    (stored i base (p.physical output) word t).mem = (store p u output word).mem :=
  patchWord_mem_congr (prepared base i t) u _ _ mem

theorem finish {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (i j : Fin 25) (live : Live p s base t i) (imm : BitVec 12)
    (load : (siteAt i).scalar = .ITYPE (imm,.Regidx 0,.Regidx 10,.ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (ret : (siteAt j).scalar = .JALR (0,.Regidx 1,.Regidx 0))
    (silent : i.val ∉ [0, 1, 2, 5, 15, 19, 22]) (quiet : j.val ∉ [0, 1, 2, 5, 15, 19, 22]) :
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

theorem Live.jumped {p : Placement} {s t : Machine} {base : Address} {i j : Fin 25}
    (l : Live p s base t i) : Live p s base (jumpAdvanced base i t (sitePC base j)) j :=
  ⟨stable_jump l.stable, l.image, pc_jumped _ _ _ _⟩

theorem Live.fallen {p : Placement} {s t : Machine} {base : Address} {i j : Fin 25}
    (l : Live p s base t i) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (fallthrough base i t) j := by
  refine ⟨stable_fallthrough l.stable, l.image, ?_⟩
  rw [pc_fallen, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem test3 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 3)
    {x : Address} (left : t.regs.get? .x14 = some x) :
    Prefix p base stop state query out q t [event base 3]
      (if x = 0#64 then jumpAdvanced base 3 t (sitePC base 21) else fallthrough base 3 t) := by
  have target : sitePC base 3 + sign_extend (m := 64) (50#13) = sitePC base 21 := by
    change base + 6#64 + 50#64 = base + 56#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 3 live.pc (.Regidx 14) (.Regidx 0) x 0 true 50 rfl
    (fun u regs => reg14 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 56 b.even (by decide))
  simpa using run

theorem test7 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 7)
    {x : Address} (left : t.regs.get? .x5 = some x) :
    Prefix p base stop state query out q t [event base 7]
      (if x = 0#64 then jumpAdvanced base 7 t (sitePC base 11) else fallthrough base 7 t) := by
  have target : sitePC base 7 + sign_extend (m := 64) (10#13) = sitePC base 11 := by
    change base + 20#64 + 10#64 = base + 30#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 7 live.pc (.Regidx 5) (.Regidx 0) x 0 true 10 rfl
    (fun u regs => reg5 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 30 b.even (by decide))
  simpa using run

theorem test18 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 18)
    {x : Address} (left : t.regs.get? .x15 = some x) :
    Prefix p base stop state query out q t [event base 18]
      (if x = 0#64 then jumpAdvanced base 18 t (sitePC base 22) else fallthrough base 18 t) := by
  have target : sitePC base 18 + sign_extend (m := 64) (10#13) = sitePC base 22 := by
    change base + 48#64 + 10#64 = base + 58#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 18 live.pc (.Regidx 15) (.Regidx 0) x 0 true 10 rfl
    (fun u regs => reg15 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 58 b.even (by decide))
  simpa using run

theorem back10 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 10) :
    Prefix p base stop state query out q t [event base 10] (jumpAdvanced base 10 t (sitePC base 3)) := by
  have target : sitePC base 10 + sign_extend (m := 64) (-22#21) = sitePC base 3 := by
    change base + 28#64 + sign_extend (m := 64) (-22#21) = base + 6#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 10 live.pc (-22) rfl target
    (evenOffset base 6 b.even (by decide))

theorem back20 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 20) :
    Prefix p base stop state query out q t [event base 20] (jumpAdvanced base 20 t (sitePC base 16)) := by
  have target : sitePC base 20 + sign_extend (m := 64) (-10#21) = sitePC base 16 := by
    change base + 54#64 + sign_extend (m := 64) (-10#21) = base + 44#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 20 live.pc (-10) rfl target
    (evenOffset base 44 b.even (by decide))

end Libp2p.AllocSlot.RISCV64
