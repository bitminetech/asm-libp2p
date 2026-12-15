import Proofs.StreamIsProposalRISCV64Store

import Requirements.StreamIsProposalRISCV64Equal

namespace Libp2p.StreamIsProposal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)

theorem stored_memory {p : Placement} {t u : Machine} (i : Fin 23)
    (base output word : Address) (mem : t.mem = u.mem) :
    (stored i base (p.physical output) word t).mem = (store p u output word).mem :=
  patchWord_mem_congr (prepared base i t) u _ _ mem

theorem finish {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (i j : Fin 23) (live : Live p s base t i) (imm : BitVec 12)
    (load : (siteAt i).scalar = .ITYPE (imm,.Regidx 0,.Regidx 10,.ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (ret : (siteAt j).scalar = .JALR (0,.Regidx 1,.Regidx 0))
    (silent : i.val ∉ [1, 2, 8, 14, 15, 20]) (quiet : j.val ∉ [1, 2, 8, 14, 15, 20]) :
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

theorem Live.jumped {p : Placement} {s t : Machine} {base : Address} {i j : Fin 23}
    (l : Live p s base t i) : Live p s base (jumpAdvanced base i t (sitePC base j)) j :=
  ⟨stable_jump l.stable, l.image, pc_jumped _ _ _ _⟩

theorem Live.fallen {p : Placement} {s t : Machine} {base : Address} {i j : Fin 23}
    (l : Live p s base t i) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (fallthrough base i t) j := by
  refine ⟨stable_fallthrough l.stable, l.image, ?_⟩
  rw [pc_fallen, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem test9 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 9)
    {x y : Address} (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query out q t [event base 9]
      (if x ≠ y then jumpAdvanced base 9 t (sitePC base 19) else fallthrough base 9 t) := by
  have target : sitePC base 9 + sign_extend (m := 64) (34#13) = sitePC base 19 := by
    change base + 24#64 + 34#64 = base + 58#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 9 live.pc (.Regidx 5) (.Regidx 15) x y false 34 rfl
    (fun u regs => reg5 u _ (prep_read left regs (by decide)))
    (fun u regs => reg15 u _ (prep_read right regs (by decide)))
    target (evenOffset base 58 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test11 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 11)
    {x y : Address} (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x15 = some y) :
    Prefix p base stop state query out q t [event base 11]
      (if x = y then jumpAdvanced base 11 t (sitePC base 20) else fallthrough base 11 t) := by
  have target : sitePC base 11 + sign_extend (m := 64) (30#13) = sitePC base 20 := by
    change base + 30#64 + 30#64 = base + 60#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 11 live.pc (.Regidx 6) (.Regidx 15) x y true 30 rfl
    (fun u regs => reg6 u _ (prep_read left regs (by decide)))
    (fun u regs => reg15 u _ (prep_read right regs (by decide)))
    target (evenOffset base 60 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem test16 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 16)
    {x y : Address} (left : t.regs.get? .x7 = some x) (right : t.regs.get? .x28 = some y) :
    Prefix p base stop state query out q t [event base 16]
      (if x ≠ y then jumpAdvanced base 16 t (sitePC base 19) else fallthrough base 16 t) := by
  have target : sitePC base 16 + sign_extend (m := 64) (8#13) = sitePC base 19 := by
    change base + 50#64 + 8#64 = base + 58#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 16 live.pc (.Regidx 7) (.Regidx 28) x y false 8 rfl
    (fun u regs => reg7 u _ (prep_read left regs (by decide)))
    (fun u regs => reg28 u _ (prep_read right regs (by decide)))
    target (evenOffset base 58 b.even (by decide))
  by_cases h : x = y <;> simpa [h] using run

theorem back18 {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 18) :
    Prefix p base stop state query out q t [event base 18] (jumpAdvanced base 18 t (sitePC base 11)) := by
  have target : sitePC base 18 + sign_extend (m := 64) (-26#21) = sitePC base 11 := by
    change base + 56#64 + sign_extend (m := 64) (-26#21) = base + 30#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 18 live.pc (-26) rfl target
    (evenOffset base 30 b.even (by decide))

end Libp2p.StreamIsProposal.RISCV64
