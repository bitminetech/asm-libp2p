import Proofs.KeepOutboundRISCV64Restore

namespace Libp2p.KeepOutbound.RISCV64
open Reference.KeepOutbound
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


theorem ret (e : Entry c p s saved) (h : Live c p s t 82) (link : GPR.x1.get t c.stop) :
    ClosedStep c p 82 t (taken c.base 82 t c.stop) := by
  intro ws safe
  let m := prepare c.base 82 (applyPeerWrites t ws)
  have ready := live_peers h ws safe
  have st : Stable p s m := stable_put ready.stable .nextPC _ rfl
  have prof := e.profile m st
  have effect : (executeScalar (siteAt 82).scalar).run m =
      .ok (.Retire_Success ()) (put m .nextPC c.stop) :=
    VarintLength.RISCV64.execute_return m c.stop (sequential c.base 82)
      (prepare_get (base:=c.base) (i:=82) (peer_get link ws)) (read_put _ _ _) e.returnEven ⟨prof.1,prof.2.1⟩
  have step := (context e ready.stable ready.image 82 ready.pc).retire effect _ (read_put _ _ _)
  simpa only [m,taken,prepare,put_peers] using one e ready step rfl

theorem taken_get {a x : Address} {r : GPR} (h : r.get t x) :
    r.get (taken c.base i t a) x := by
  unfold GPR.get taken
  rw [read_put_other _ _ _ _ r.pc_ne.symm,read_put_other _ _ _ _ r.next_ne.symm]
  exact prepare_get h

structure Post (c : Call) (p : Mapping) (s u : Machine) (saved : Fin 13 → Address) : Prop where
  stable : Stable p s u
  pc : u.regs.get? .PC = some c.stop
  stack : u.regs.get? .x2 = some c.stack
  zero : u.regs.get? .x10 = some (0#64)
  regs : regsKnown u saved
  mem : Data c p s saved (adjust c.input) u

theorem epilogue (e : Entry c p s saved) (h : Restoring c p s t saved 13) :
    ∃ u, Prefix c p t [eventAt c 81,eventAt c 82] u ∧ Post c p s u saved := by
  have live : Live c p s t 81 := h.live
  let m := advance c.base 81 t .x2 c.stack
  have sum : c.frame + (128#12).signExtend 64 = c.stack := BitVec.sub_add_cancel _ _
  have a81 := closed_addi e live .x2 .x2 128 rfl h.sp sum rfl
  have next : Live c p s m 82 := live_advance live .x2 c.stack rfl
  have link : saved 0 = c.stop := Option.some.inj
    ((show s.regs.get? .x1 = some (saved 0) from e.saved 0).symm.trans e.link)
  have ra : GPR.x1.get m c.stop := by
    rw [← link]
    exact advance_keeps (by decide) (h.regs 0 (by decide))
  have a82 := ret e next ra
  refine ⟨_,.next a81 (.next a82 (.nil _)),stable_put (stable_put (stable_put next.stable
    .nextPC _ rfl) .nextPC _ rfl) .PC _ rfl,read_put _ _ _,
    taken_get (c:=c) (i:=82) (a:=c.stop) (advance_get c.base 81 t .x2 c.stack),
    taken_get (c:=c) (i:=82) (a:=c.stop) (t:=m) (advance_keeps (by decide) h.zero),?_,h.mem.same rfl⟩
  intro k
  have diff : ∀ l : Fin 13, (frameReg l).reg ≠ GPR.x2.reg := by decide +kernel
  exact taken_get (advance_keeps (diff k) (h.regs k k.isLt))

theorem finish (e : Entry c p s saved) (live : Live c p s t 67)
    (sp : GPR.x2.get t c.frame) (mem : Data c p s saved (adjust c.input) t) :
    ∃ u, Prefix c p t (([67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82] : List (Fin 83)).map (eventAt c)) u ∧
      Post c p s u saved := by
  let m := advance c.base 67 t .x10 (0#64)
  have a67 : ClosedStep c p 67 t m :=
    closed_register e live .x10 (0#64) (fun _ _ => VarintLength.RISCV64.execute_zero _) (fun _ => rfl)
  have h : Restoring c p s m saved 0 :=
    ⟨live_advance live _ _ rfl,advance_keeps (by decide) sp,advance_get _ _ _ _ _,
      fun _ hn => False.elim (Nat.not_lt_zero _ hn),mem.same rfl⟩
  obtain ⟨v,path,regs⟩ := restoreAll e h
  obtain ⟨u,tail,ok⟩ := epilogue e regs
  exact ⟨u,.next a67 (path.append tail),ok⟩

end Libp2p.KeepOutbound.RISCV64
