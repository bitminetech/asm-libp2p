import Proofs.AppStreamRISCV64Resume
import Proofs.KeepOutboundRISCV64BranchOps

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine executeScalar)
open MplexHeader.RISCV64 (Outside physicalApart)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 write_x1 write_x5)
open VarintLength.RISCV64 (applyPeerWrites applyPeerWrites_regs put_peers region_contains_offset)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]
variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 23}

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

omit placement inner in
theorem read_x6 (m : Machine) (x : Address) (h : m.regs.get? .x6 = some x) :
    (rX_bits (r 6)).run m = .ok x m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x6 x h]

omit placement inner in
theorem read_x7 (m : Machine) (x : Address) (h : m.regs.get? .x7 = some x) :
    (rX_bits (r 7)).run m = .ok x m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x7 x h]

omit placement inner in
theorem read_x28 (m : Machine) (x : Address) (h : m.regs.get? .x28 = some x) :
    (rX_bits (r 28)).run m = .ok x m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x28 x h]

omit placement inner in
theorem read_x29 (m : Machine) (x : Address) (h : m.regs.get? .x29 = some x) :
    (rX_bits (r 29)).run m = .ok x m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x29 x h]

omit placement inner in
theorem readZero (m : Machine) : (rX_bits (r 0)).run m = .ok 0#64 m := rfl

structure Flow (c : Call) (p : Mapping) (s t u : Machine) (i j : Fin 23) : Prop where
  edge : ClosedStep c p (c.live p s) i t u
  active : Active c p s u j
  regs : ∀ reg, reg ≠ .PC → reg ≠ .nextPC → u.regs.get? reg = t.regs.get? reg
  mem : u.mem = t.mem

theorem control (b : Boundary c p s) (a : Active c p s t i)
    (target next : Fin 23) (cond : Prop) [Decidable cond]
    (seq : sequential 0 i = sitePC 0 next)
    (obs : observed c.base i t = wrapperEvent c (c.live p s) i)
    (handler : ∀ m, m.regs = (prepare c.base i t).regs → Stable p s m →
      (executeScalar (siteAt i).scalar).run m =
        .ok (.Retire_Success ()) (if cond then put m .nextPC (sitePC c.base target) else m)) :
    ∃ u, Flow c p s t u i (if cond then target else next) := by
  have h (w : List Peer) (safe : ∀ x ∈ w, PeerSafe c p x.1) :=
    handler (prepare c.base i (applyPeerWrites t w))
      (by simp only [prepare, put, applyPeerWrites_regs])
      ((b.peerReady a.stable a.loaded _ a.pc w safe).1.put .nextPC _ rfl)
  by_cases yes : cond
  · rw [if_pos yes]
    let u := put (put (prepare c.base i t) .nextPC (sitePC c.base target)) .PC (sitePC c.base target)
    have regs (reg : Register) (pc : reg ≠ .PC) (np : reg ≠ .nextPC) :
        u.regs.get? reg = t.regs.get? reg := by
      unfold u
      rw [ read_put_other _ _ _ _ pc, read_put_other _ _ _ _ np, prepare_read np]
    refine ⟨u, ⟨obs, ?_⟩, ⟨((a.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl,
      a.loaded.memory rfl, read_put _ _ _, (regs .x2 (by decide) (by decide)).trans a.stack⟩, regs, rfl⟩
    intro w safe
    have eff := h w safe
    rw [if_pos yes] at eff
    have ready := (b.peerReady a.stable a.loaded _ a.pc w safe).2.2
    simpa only [u, prepare_peers, put_peers] using ready.retire eff _ (read_put _ _ _)
  · rw [if_neg yes]
    let u := put (prepare c.base i t) .PC (sequential c.base i)
    have regs (reg : Register) (pc : reg ≠ .PC) (np : reg ≠ .nextPC) :
        u.regs.get? reg = t.regs.get? reg :=
      (read_put_other _ _ _ _ pc).trans (prepare_read np)
    refine ⟨u, ⟨obs, ?_⟩, ⟨(a.stable.put .nextPC _ rfl).put .PC _ rfl,
      a.loaded.memory rfl, (read_put _ _ _).trans (congrArg some (pc_next _ _ _ seq)),
      (regs .x2 (by decide) (by decide)).trans a.stack⟩, regs, rfl⟩
    intro w safe
    have eff := h w safe
    rw [if_neg yes] at eff
    have ready := (b.peerReady a.stable a.loaded _ a.pc w safe).2.2
    simpa only [u, prepare_peers, put_peers] using ready.retire eff (sequential c.base i) (read_put _ _ _)

theorem evenSite (b : Boundary c p s) (k : Fin 23) :
    Sail.BitVec.access (sitePC c.base k) 0 = 0#1 :=
  VarintLength.RISCV64.aligned_offset c.base b.textEven _
    (site_bounds (show siteAt k ∈ sites from List.getElem_mem k.isLt)).2.1

theorem check9 (b : Boundary c p s) (a : Active c p s t 9) (x : Address)
    (first : t.regs.get? .x7 = some x) :
    ∃ u, Flow c p s t u 9 (if x = 0#64 then 18 else 10) := by
  apply control b a 18 10 _ rfl rfl
  intro m eq stable
  have pc : m.regs.get? .PC = some (sitePC c.base 9) := by
    rw [eq, prepare_read (by decide)]
    exact a.pc
  have dest : sitePC c.base 9 + sign_extend (m := 64) 30#13 = sitePC c.base 18 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact KeepOutbound.RISCV64.execute_beq m _ x 0#64 (r 7) (r 0) 30 _ pc
    (read_x7 m _ (by rw [eq, prepare_read (by decide)]; exact first))
    (readZero m) dest (evenSite b _) (b.profile m stable).1

theorem check13 (b : Boundary c p s) (a : Active c p s t 13) (x : Address)
    (first : t.regs.get? .x28 = some x) (second : t.regs.get? .x29 = some applicationKind) :
    ∃ u, Flow c p s t u 13 (if x ≠ applicationKind then 17 else 14) := by
  apply control b a 17 14 _ rfl rfl
  intro m eq stable
  have pc : m.regs.get? .PC = some (sitePC c.base 13) := by
    rw [eq, prepare_read (by decide)]
    exact a.pc
  have dest : sitePC c.base 13 + sign_extend (m := 64) 16#13 = sitePC c.base 17 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact KeepOutbound.RISCV64.execute_bne m _ x applicationKind (r 28) (r 29) 16 _ pc
    (read_x28 m _ (by rw [eq, prepare_read (by decide)]; exact first))
    (read_x29 m _ (by rw [eq, prepare_read (by decide)]; exact second)) dest (evenSite b _) (b.profile m stable).1

theorem check16 (b : Boundary c p s) (a : Active c p s t 16) (x : Address)
    (first : t.regs.get? .x28 = some x) :
    ∃ u, Flow c p s t u 16 (if x ≠ 0#64 then 18 else 17) := by
  apply control b a 18 17 _ rfl rfl
  intro m eq stable
  have pc : m.regs.get? .PC = some (sitePC c.base 16) := by
    rw [eq, prepare_read (by decide)]
    exact a.pc
  have dest : sitePC c.base 16 + sign_extend (m := 64) 6#13 = sitePC c.base 18 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact KeepOutbound.RISCV64.execute_bne m _ x 0#64 (r 28) (r 0) 6 _ pc
    (read_x28 m _ (by rw [eq, prepare_read (by decide)]; exact first))
    (readZero m) dest (evenSite b _) (b.profile m stable).1


end Libp2p.AppStream.RISCV64
