import Proofs.MsProtoPutRISCV64Branches
import Proofs.MsProtoPutRISCV64Store

import Requirements.MsProtoPutRISCV64Equal

namespace Libp2p.MsProtoPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
set_option maxRecDepth 4500
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)

theorem stored_memory {p : Placement} {t u : Machine} (i : Fin 27)
    (base output word : Address) (mem : t.mem = u.mem) :
    (stored i base (p.physical output) word t).mem = (store p u output word).mem :=
  patchWord_mem_congr (prepared base i t) u _ _ mem

theorem finish {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q)
    (i j : Fin 27) (live : Live p s base t i) (imm : BitVec 12)
    (load : (siteAt i).scalar = .ITYPE (imm,.Regidx 0,.Regidx 10,.ADDI))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (ret : (siteAt j).scalar = .JALR (0,.Regidx 1,.Regidx 0))
    (silent : i.val ∉ [0,1,4,9,13,17,19,24]) (quiet : j.val ∉ [0,1,4,9,13,17,19,24]) :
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

theorem Live.jumped {p : Placement} {s t : Machine} {base : Address} {i j : Fin 27}
    (l : Live p s base t i) : Live p s base (jumpAdvanced base i t (sitePC base j)) j :=
  ⟨stable_jump l.stable, l.image, pc_jumped _ _ _ _⟩

theorem Live.fallen {p : Placement} {s t : Machine} {base : Address} {i j : Fin 27}
    (l : Live p s base t i) (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    Live p s base (fallthrough base i t) j := by
  refine ⟨stable_fallthrough l.stable, l.image, ?_⟩
  rw [pc_fallen, sequentialTarget, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, next]

theorem test {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 15)
    {x y : Address} (left : t.regs.get? .x12 = some x) (right : t.regs.get? .x13 = some y) :
    Prefix p base stop state query out q t [event base 15]
      (if x = y then jumpAdvanced base 15 t (sitePC base 22) else fallthrough base 15 t) := by
  have target : sitePC base 15 + sign_extend (m := 64) (24#13) = sitePC base 22 := by
    change base + 42#64 + 24#64 = base + 66#64
    rw [BitVec.add_assoc]; rfl
  rw [← observe_quiet _ _ _ (by decide)]
  have run := branch_prefix b live.stable live.image 15 live.pc (.Regidx 12) (.Regidx 13) x y true 24 rfl
    (fun u regs => reg12 u _ (prep_read left regs (by decide)))
    (fun u regs => reg13 u _ (prep_read right regs (by decide)))
    target (evenOffset base 66 b.even (by decide))
  simpa using run

theorem back {p : Placement} {s t : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) (live : Live p s base t 21) :
    Prefix p base stop state query out q t [event base 21] (jumpAdvanced base 21 t (sitePC base 15)) := by
  have target : sitePC base 21 + sign_extend (m := 64) (-22#21) = sitePC base 15 := by
    change base + 64#64 + sign_extend (m := 64) (-22#21) = base + 42#64
    rw [BitVec.add_assoc]
    exact congrArg (base + ·) (by decide +kernel)
  rw [← observe_quiet _ _ _ (by decide)]
  exact jump_prefix b live.stable live.image 21 live.pc (-22) rfl target
    (evenOffset base 42 b.even (by decide))

end Libp2p.MsProtoPut.RISCV64
