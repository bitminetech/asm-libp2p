import Proofs.OnSentRISCV64Invoke
import Proofs.KeepOutboundRISCV64BranchOps

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

open QEvent.RISCV64 (applyPeerWrites_regs put_peers executeScalar)

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

theorem read7 (m : Machine) (x : Address) (h : m.regs.get? .x7 = some x) :
    (rX_bits (.Regidx 7)).run m = .ok x m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x7 x h]

theorem peerReady (b : Entry c p s) (a : AtSite c p s t i) (w : List Peer)
    (safe : ∀ x ∈ w, PeerSafe c p x.1) :
    Stable p s (applyPeerWrites t w) ∧ FetchContext (p.view (applyPeerWrites t w)) (applyPeerWrites t w) c.base i := by
  have st := a.stable.trans (Stable.peers t w (fun x h => (safe x h).1))
  exact ⟨st, b.ready st (a.loaded.peers b w safe) i (by rw [applyPeerWrites_regs]; exact a.pc)⟩

structure Flow (c : Call) (p : Mapping) (s t u : Machine) (i j : Fin 24) : Prop where
  edge : ClosedStep c p s i t u
  active : AtSite c p s u j
  regs : ∀ reg, reg ≠ .PC → reg ≠ .nextPC → u.regs.get? reg = t.regs.get? reg
  mem : u.mem = t.mem

theorem control (b : Entry c p s) (a : AtSite c p s t i)
    (target next : Fin 24) (cond : Prop) [Decidable cond]
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (obs : observed c i t = expected c p s i)
    (handler : ∀ m, m.regs = (prepare c.base i t).regs → Stable p s m →
      (executeScalar (siteAt i).scalar).run m =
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
    refine ⟨u, ⟨wrapper_live b i a.pc, obs, ?_⟩, ⟨((a.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl,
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
    refine ⟨u, ⟨wrapper_live b i a.pc, obs, ?_⟩, ⟨(a.stable.put .nextPC _ rfl).put .PC _ rfl,
      a.loaded.memory rfl, (read_put _ _ _).trans (congrArg some (next_pc _ _ _ seq))⟩, regs, rfl⟩
    intro w safe
    have eff := h w safe
    rw [if_neg yes] at eff
    have ready := (peerReady b a w safe).2
    simpa only [u, prepare, put_peers] using ready.retire eff (sequential c.base i) (read_put _ _ _)

theorem evenSite (b : Entry c p s) (k : Fin 24) :
    Sail.BitVec.access (sitePC c.base k) 0 = 0#1 :=
  VarintLength.RISCV64.aligned_offset c.base b.textEven _
    (site_bounds (show siteAt k ∈ sites from List.getElem_mem k.isLt)).2.1

theorem checkMiss (b : Entry c p s) (a : AtSite c p s t 8) (x : Address)
    (first : t.regs.get? .x7 = some x) :
    ∃ u, Flow c p s t u 8 (if x = 0#64 then 20 else 9) := by
  apply control b a 20 9 _ rfl rfl
  intro m eq stable
  have pc : m.regs.get? .PC = some (sitePC c.base 8) := by
    rw [eq, prepare_read (by decide)]
    exact a.pc
  have dest : sitePC c.base 8 + sign_extend (m := 64) 36#13 = sitePC c.base 20 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact KeepOutbound.RISCV64.execute_beq m _ x 0#64 (.Regidx 7) (.Regidx 0) 36 _ pc
    (read7 m _ (by rw [eq, prepare_read (by decide)]; exact first))
    rfl dest (evenSite b _) (b.wrapperProfile m stable).compressed

theorem checkAmount (b : Entry c p s) (a : AtSite c p s t 14) (old count : Address)
    (first : t.regs.get? .x5 = some old) (second : t.regs.get? .x6 = some count) :
    ∃ u, Flow c p s t u 14 (if count.toNat < old.toNat then 16 else 15) := by
  apply control b a 16 15 _ rfl rfl
  intro m eq stable
  have pc : m.regs.get? .PC = some (sitePC c.base 14) := by
    rw [eq, prepare_read (by decide)]
    exact a.pc
  have dest : sitePC c.base 14 + sign_extend (m := 64) 6#13 = sitePC c.base 16 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact KeepOutbound.RISCV64.execute_bltu m _ count old (.Regidx 6) (.Regidx 5) 6 _ pc
    (read6 m _ (by rw [eq, prepare_read (by decide)]; exact second))
    (read5 m _ (by rw [eq, prepare_read (by decide)]; exact first)) dest (evenSite b _)
    (b.wrapperProfile m stable).compressed

theorem jumpFinish (b : Entry c p s) (a : AtSite c p s t 19) :
    ∃ u, Flow c p s t u 19 21 := by
  have pth : ∃ u, Flow c p s t u 19 (if True then 21 else 20) := by
    apply control b a 21 20 True rfl rfl
    intro m eq stable
    have pc : m.regs.get? .PC = some (sitePC c.base 19) := by
      rw [eq, prepare_read (by decide)]
      exact a.pc
    have dest : sitePC c.base 19 + sign_extend (m := 64) 4#21 = sitePC c.base 21 := by
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
    have jump := KeepOutbound.RISCV64.execute_unlinked_jump m _ (sequential c.base 19) 4#21 pc
      (by rw [eq]; exact read_put _ _ _) (dest.symm ▸ evenSite b 21) (b.wrapperProfile m stable).compressed
    rw [dest] at jump
    exact jump
  exact pth

end Libp2p.OnSent.RISCV64
