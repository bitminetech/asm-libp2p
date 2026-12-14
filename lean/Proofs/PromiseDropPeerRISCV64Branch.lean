import Proofs.PromiseDropPeerRISCV64Control
import Proofs.KeepOutboundRISCV64BranchOps

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

open QEvent.RISCV64 (applyPeerWrites_regs)
open VarintLength.RISCV64 (aligned_offset)

theorem bne (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (i fall jump : Fin 12) (pc : t.regs.get? .PC = some (sitePC c.base i))
    (x y : Address) (left right : regidx) (disp : BitVec 13)
    (ins : (siteAt i).scalar = .BTYPE (disp,right,left,.BNE))
    (lx : (rX_bits left).run (prepare c.base i t) = .ok x (prepare c.base i t))
    (ry : (rX_bits right).run (prepare c.base i t) = .ok y (prepare c.base i t))
    (dest : sitePC c.base i + sign_extend (m := 64) disp = sitePC c.base jump)
    (next : sequential c.base i = sitePC c.base fall) :
    ∃ u, ClosedStep c p t u (event c i) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base (if x = y then fall else jump)) ∧
      u.mem = t.mem ∧ ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  let m := prepare c.base i t
  let written := if x ≠ y then put m .nextPC (sitePC c.base jump) else m
  have st : Stable p s m := stable.put .nextPC _ rfl
  have atPC : m.regs.get? .PC = some (sitePC c.base i) := (prepareRead (by decide)).trans pc
  have valid := (site_bounds (show siteAt jump ∈ sites from List.getElem_mem jump.isLt)).2.1
  have aligned := aligned_offset c.base e.textEven _ valid
  have effect : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt i).scalar).run (applyPeerWrites m writes) =
      .ok (.Retire_Success ()) (applyPeerWrites written writes) := by
    intro writes safe
    have profile := e.profile _ (st.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    rw [ins]
    change (execute_BTYPE disp right left .BNE).run _ = _
    rw [KeepOutbound.RISCV64.execute_bne _ _ _ _ _ _ _ _ (by rw [applyPeerWrites_regs]; exact atPC)
      (Commutes.readX _ lx writes) (Commutes.readX _ ry writes) dest aligned profile.compressed]
    unfold written
    split <;> simp [peerPut,m]
  let goal := sitePC c.base (if x = y then fall else jump)
  have target : written.regs.get? .nextPC = some goal := by
    by_cases h : x = y
    · simp only [written,goal,h,ne_eq,not_true_eq_false,if_false,if_true]
      rw [← next]
      exact read_put _ _ _
    · simp only [written,goal,if_pos (show x ≠ y from h),if_neg h]
      exact read_put _ _ _
  have obs : observed c.base (siteAt i) t = event c i := by
    simp only [observed,ins]; rfl
  have edge := e.closedRetire stable loaded i pc effect _ target
  rw [obs] at edge
  have st' : Stable p s written := by unfold written;split;exact st.put .nextPC _ rfl;exact st
  have mem : written.mem = t.mem := by unfold written;split <;> rfl
  refine ⟨_,edge,st'.put .PC _ rfl,loaded.memory mem,read_put _ _ _,mem,?_⟩
  intro r a b
  rw [read_put_other _ _ _ _ a]
  unfold written
  split
  · rw [read_put_other _ _ _ _ b];exact prepareRead b
  · exact prepareRead b

theorem branch6 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 6)) (v : Address)
    (x : t.regs.get? .x14 = some v) (y : t.regs.get? .x15 = some c.key) :
    ∃ u, ClosedStep c p t u (event c 6) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base (if v = c.key then 7 else 8)) ∧
      u.mem = t.mem ∧ ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  exact bne e stable loaded 6 7 8 pc v c.key (.Regidx 14) (.Regidx 15) 6 rfl
    (read14 _ _ ((prepareRead (by decide)).trans x)) (read15 _ _ ((prepareRead (by decide)).trans y))
    (by change c.base + 16#64 + 6#64 = c.base + 22#64;rw [BitVec.add_assoc];rfl)
    (readyAddress _ _ _ rfl)

theorem branch10 (e : Entry c p s) (stable : Stable p s t) (loaded : Loaded c p t)
    (pc : t.regs.get? .PC = some (sitePC c.base 10)) (n : Nat)
    (x : t.regs.get? .x10 = some (BitVec.ofNat 64 n)) (bound : n < 2^64) :
    ∃ u, ClosedStep c p t u (event c 10) ∧ Stable p s u ∧ Loaded c p u ∧
      u.regs.get? .PC = some (sitePC c.base (if n = 0 then 11 else 5)) ∧
      u.mem = t.mem ∧ ∀ r, r ≠ .PC → r ≠ .nextPC → u.regs.get? r = t.regs.get? r := by
  have eq : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    constructor
    · intro h
      have a := congrArg BitVec.toNat h
      simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,BitVec.toNat_zero] using a
    · rintro rfl; rfl
  simp only [← eq]
  exact bne e stable loaded 10 11 5 pc _ 0#64 (.Regidx 10) (.Regidx 0) (-14) rfl
    (read10 _ _ ((prepareRead (by decide)).trans x)) rfl
    (by change c.base + 28#64 + (-14#64) = c.base + 14#64;rw [BitVec.add_assoc];rfl)
    (readyAddress _ _ _ rfl)

end Libp2p.PromiseDropPeer.RISCV64
