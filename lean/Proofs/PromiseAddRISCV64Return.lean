import Proofs.PromiseAddRISCV64Observations
import Proofs.PromiseAddRISCV64Store

import Requirements.PromiseAddRISCV64Equal

namespace Libp2p.PromiseAdd.RISCV64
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
    (silent : i.val ∉ [3, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) (quiet : j.val ∉ [3, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]) :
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

theorem test {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 2)
    {x : Address} (left : t.regs.get? .x13 = some x) :
    Prefix p base stop state query q t [event base 2]
      (if x = 0#64 then jumpAdvanced base 2 t (sitePC base 24) else fallthrough base 2 t) := by
  have target : sitePC base 2 + sign_extend (m := 64) (50#13) = sitePC base 24 := by
    change base + 6#64 + 50#64 = base + 56#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 2 live.pc (.Regidx 13) (.Regidx 0) x 0 true 50 rfl
    (fun u regs => reg13 u _ (prep_read left regs (by decide)))
    (fun _ _ => rfl)
    target (evenOffset base 56 b.even (by decide))
  simpa using run

theorem checkSlot {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 4)
    {peer : Address} (left : t.regs.get? .x15 = some peer) (right : t.regs.get? .x14 = some free) :
    Prefix p base stop state query q t [event base 4]
      (if peer = free then jumpAdvanced base 4 t (sitePC base 8) else fallthrough base 4 t) := by
  have target : sitePC base 4 + sign_extend (m := 64) (12#13) = sitePC base 8 := by
    change base + 10#64 + 12#64 = base + 22#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 4 live.pc (.Regidx 15) (.Regidx 14) peer free true 12 rfl
    (fun u regs => reg15 u _ (prep_read left regs (by decide)))
    (fun u regs => reg14 u _ (prep_read right regs (by decide)))
    target (evenOffset base 22 b.even (by decide))
  simpa using run

theorem back {p : Placement} {s t : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) (live : Live p s base t 7) :
    Prefix p base stop state query q t [event base 7] (jumpAdvanced base 7 t (sitePC base 2)) := by
  have target : sitePC base 7 + sign_extend (m := 64) (-14#21) = sitePC base 2 := by
    change base + 20#64 + sign_extend (m := 64) (-14#21) = base + 6#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 7 live.pc (-14) rfl target
    (evenOffset base 6 b.even (by decide))

end Libp2p.PromiseAdd.RISCV64
