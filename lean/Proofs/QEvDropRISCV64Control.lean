import Proofs.QEvDropRISCV64Init
import Proofs.MplexHeaderRISCV64
import Proofs.KeepOutboundRISCV64BranchOps

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

open QEvent.RISCV64 (applyPeerWrites_regs put_peers)

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

theorem peerReady (b : Entry c p s) (a : AtSite c p s t i) (w : List Peer)
    (safe : ∀ x ∈ w, PeerSafe c p x.1) :
    Stable p s (applyPeerWrites t w) ∧ FetchContext (p.view (applyPeerWrites t w)) (applyPeerWrites t w) c.base i := by
  have st := a.stable.trans (Stable.peers t w (fun x h => (safe x h).1))
  exact ⟨st, b.ready st (a.loaded.peers b w safe) i (by rw [applyPeerWrites_regs]; exact a.pc)⟩

structure Flow (c : Call) (p : Placement) (s t u : Machine) (i j : Fin 33) : Prop where
  edge : ClosedStep c p i (wrapperEvent c i) t u
  active : AtSite c p s u j
  regs : ∀ reg, reg ≠ .PC → reg ≠ .nextPC → u.regs.get? reg = t.regs.get? reg
  mem : u.mem = t.mem

theorem control (b : Entry c p s) (a : AtSite c p s t i)
    (target next : Fin 33) (cond : Prop) [Decidable cond]
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (obs : observed c i t = wrapperEvent c i)
    (handler : ∀ m, m.regs = (prepare c.base i t).regs → Stable p s m →
      (execute (siteAt i).scalar).run m =
        .ok (.Retire_Success ()) (if cond then put m .nextPC (sitePC c.base target) else m)) :
    ∃ u, Flow c p s t u i (if cond then target else next) := by
  have h (w : List Peer) (safe : ∀ x ∈ w, PeerSafe c p x.1) :=
    handler (prepare c.base i (applyPeerWrites t w))
      (by simp only [prepare, put, applyPeerWrites_regs])
      ((peerReady b a w safe).1.put .nextPC _ rfl)
  by_cases yes : cond
  · rw [if_pos yes]
    let u := put (put (prepare c.base i t) .nextPC (sitePC c.base target)) .PC (sitePC c.base target)
    have regs (reg : Register) (pc : reg ≠ .PC) (np : reg ≠ .nextPC) :
        u.regs.get? reg = t.regs.get? reg := by
      unfold u
      rw [ read_put_other _ _ _ _ pc, read_put_other _ _ _ _ np, prepare_read np]
    refine ⟨u, ⟨obs, ?_⟩, ⟨((a.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl,
      a.loaded.memory rfl, read_put _ _ _⟩, regs, rfl⟩
    intro w safe
    have eff := h w safe
    rw [if_pos yes] at eff
    have ready := (peerReady b a w safe).2
    simpa only [u, prepare, put_peers] using ready.retire eff _ (read_put _ _ _)
  · rw [if_neg yes]
    let u := put (prepare c.base i t) .PC (sequential c.base i)
    have regs (reg : Register) (pc : reg ≠ .PC) (np : reg ≠ .nextPC) :
        u.regs.get? reg = t.regs.get? reg :=
      (read_put_other _ _ _ _ pc).trans (prepare_read np)
    refine ⟨u, ⟨obs, ?_⟩, ⟨(a.stable.put .nextPC _ rfl).put .PC _ rfl,
      a.loaded.memory rfl, (read_put _ _ _).trans (congrArg some (next_pc _ _ _ seq))⟩, regs, rfl⟩
    intro w safe
    have eff := h w safe
    rw [if_neg yes] at eff
    have ready := (peerReady b a w safe).2
    simpa only [u, prepare, put_peers] using ready.retire eff (sequential c.base i) (read_put _ _ _)

theorem evenSite (b : Entry c p s) (k : Fin 33) :
    Sail.BitVec.access (sitePC c.base k) 0 = 0#1 :=
  VarintLength.RISCV64.aligned_offset c.base b.textEven _
    (site_bounds (show siteAt k ∈ sites from List.getElem_mem k.isLt)).2.1

theorem read13 (m : Machine) (v : Address) (live : m.regs.get? .x13 = some v) :
    (rX_bits (.Regidx 13)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ live] <;>
    exact run_read m .x13 _ live

theorem read14 (m : Machine) (v : Address) (live : m.regs.get? .x14 = some v) :
    (rX_bits (.Regidx 14)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ live] <;>
    exact run_read m .x14 _ live

theorem read15 (m : Machine) (v : Address) (live : m.regs.get? .x15 = some v) :
    (rX_bits (.Regidx 15)).run m = .ok v m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ live] <;>
    exact run_read m .x15 _ live


theorem LoopAt.flow {cursor n : Nat} (h : LoopAt c p s t i cursor n) (f : Flow c p s t u i j) :
    LoopAt c p s u j cursor n :=
  ⟨f.active, (f.regs _ (by decide) (by decide)).trans h.stack,
    (f.regs _ (by decide) (by decide)).trans h.queue,
    (f.regs _ (by decide) (by decide)).trans h.left,
    (f.regs _ (by decide) (by decide)).trans h.position,
    (f.regs _ (by decide) (by decide)).trans h.limit,
    (f.regs _ (by decide) (by decide)).trans h.part, f.mem.trans h.mem⟩

theorem countBranch (e : Entry c p s) {cursor n : Nat} (h : LoopAt c p s t 6 cursor n)
    (fit : n < 2^64) : ∃ u, Flow c p s t u 6 (if n = 0 then 13 else 7) := by
  apply control e h.site 13 7 _ rfl rfl
  intro m eq stable
  have dest : sitePC c.base 6 + sign_extend (m := 64) 20#13 = sitePC c.base 13 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  have branch := KeepOutbound.RISCV64.execute_beq m (sitePC c.base 6) (BitVec.ofNat 64 n) 0#64
    (.Regidx 11) (.Regidx 0) 20 (sitePC c.base 13) (read_prepared eq (by decide) h.site.pc)
    (read11 m _ (read_prepared eq (by decide) h.left)) rfl dest (evenSite e 13) (e.profile m stable).compressed
  have zero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    rfl
  simp only [zero] at branch
  exact branch

theorem sizeBranch (e : Entry c p s) {cursor n : Nat} (h : LoopAt c p s t 7 cursor n)
    (fit : cursor ≤ byteCount c.records) :
    ∃ u, Flow c p s t u 7 (if byteCount c.records ≤ cursor then 13 else 8) := by
  apply control e h.site 13 8 _ rfl rfl
  intro m eq stable
  have dest : sitePC c.base 7 + sign_extend (m := 64) 18#13 = sitePC c.base 13 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  have branch := KeepOutbound.RISCV64.execute_bgeu m (sitePC c.base 7) (BitVec.ofNat 64 cursor)
    (BitVec.ofNat 64 (byteCount c.records)) (.Regidx 13) (.Regidx 14) 18 (sitePC c.base 13)
    (read_prepared eq (by decide) h.site.pc)
    (read13 m _ (read_prepared eq (by decide) h.position))
    (read14 m _ (read_prepared eq (by decide) h.limit)) dest (evenSite e 13) (e.profile m stable).compressed
  have bound : byteCount c.records ≤ 262144 := e.valid.1
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show cursor < 2^64 by omega),
    Nat.mod_eq_of_lt (show byteCount c.records < 2^64 by omega)] at branch
  exact branch

theorem again (e : Entry c p s) (a : AtSite c p s t 12) : ∃ u, Flow c p s t u 12 6 := by
  have yes : (if True then (6 : Fin 33) else 13) = 6 := rfl
  rw [← yes]
  apply control e a 6 13 True rfl rfl
  intro m eq stable
  have dest : sitePC c.base 12 + sign_extend (m := 64) (-18#21) = sitePC c.base 6 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  have np : m.regs.get? .nextPC = some (sequential c.base 12) := by
    rw [eq]
    exact read_put _ _ _
  have jump := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-18#21)
    (read_prepared eq (by decide) a.pc) np (by rw [dest]; exact evenSite e 6) (e.profile m stable).compressed
  rw [dest] at jump
  exact jump

end Libp2p.QEvDrop.RISCV64
