import Proofs.OutDropRISCV64Access
import Proofs.MplexHeaderRISCV64
import Proofs.KeepOutboundRISCV64BranchOps

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

open QEvent.RISCV64 (applyPeerWrites_regs put_peers executeScalar)

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

theorem peerReady (b : Entry c p s) (a : AtSite c p s t i) (w : List Peer)
    (safe : ∀ x ∈ w, PeerSafe c p x.1) :
    Stable p s (applyPeerWrites t w) ∧ FetchContext (p.view (applyPeerWrites t w)) (applyPeerWrites t w) c.base i := by
  have st := a.stable.trans (Stable.peers t w (fun x h => (safe x h).1))
  exact ⟨st, b.ready st (a.loaded.peers b w safe) i (by rw [applyPeerWrites_regs]; exact a.pc)⟩

structure Flow (c : Call) (p : Placement) (s t u : Machine) (i j : Fin 30) : Prop where
  edge : ClosedStep c p i t u
  active : AtSite c p s u j
  regs : ∀ reg, reg ≠ .PC → reg ≠ .nextPC → u.regs.get? reg = t.regs.get? reg
  mem : u.mem = t.mem

theorem control (b : Entry c p s) (a : AtSite c p s t i)
    (target next : Fin 30) (cond : Prop) [Decidable cond]
    (seq : (siteAt i).offset + (siteAt i).encoding.width = (siteAt next).offset)
    (obs : observed c i t = wrapperEvent c i)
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
      a.loaded.memory rfl, (read_put _ _ _).trans (congrArg some (nextPC _ _ _ seq))⟩, regs, rfl⟩
    intro w safe
    have eff := h w safe
    rw [if_neg yes] at eff
    have ready := (peerReady b a w safe).2
    simpa only [u, prepare, put_peers] using ready.retire eff (sequential c.base i) (read_put _ _ _)

theorem evenSite (b : Entry c p s) (k : Fin 30) :
    Sail.BitVec.access (sitePC c.base k) 0 = 0#1 :=
  VarintLength.RISCV64.aligned_offset c.base b.textEven _
    (site_bounds (show siteAt k ∈ sites from List.getElem_mem k.isLt)).2.1

theorem checkLength (e : Entry c p s) (a : AtSite c p s t 3)
    (first : t.regs.get? .x7 = some 768#64)
    (second : t.regs.get? .x6 = some c.lengthWord) :
    ∃ u, Flow c p s t u 3 (if capacity < c.length then 28 else 4) := by
  apply control e a 28 4 _ rfl rfl
  intro m eq stable
  have pc : m.regs.get? .PC = some (sitePC c.base 3) :=
    read_prepared eq (by decide) a.pc
  have dest : sitePC c.base 3 + sign_extend (m := 64) 62#13 = sitePC c.base 28 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact KeepOutbound.RISCV64.execute_bltu m _ 768#64 c.lengthWord (.Regidx 7) (.Regidx 6) 62 _ pc
    (read7 m _ (read_prepared eq (by decide) first))
    (read6 m _ (read_prepared eq (by decide) second)) dest (evenSite e _) (e.profile m stable).compressed

theorem checkCount (e : Entry c p s) (a : AtSite c p s t 4)
    (first : t.regs.get? .x6 = some c.lengthWord)
    (second : t.regs.get? .x5 = some c.countWord) :
    ∃ u, Flow c p s t u 4 (if c.length < c.count then 28 else 5) := by
  apply control e a 28 5 _ rfl rfl
  intro m eq stable
  have pc : m.regs.get? .PC = some (sitePC c.base 4) :=
    read_prepared eq (by decide) a.pc
  have dest : sitePC c.base 4 + sign_extend (m := 64) 58#13 = sitePC c.base 28 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact KeepOutbound.RISCV64.execute_bltu m _ c.lengthWord c.countWord (.Regidx 6) (.Regidx 5) 58 _ pc
    (read6 m _ (read_prepared eq (by decide) first))
    (read5 m _ (read_prepared eq (by decide) second)) dest (evenSite e _) (e.profile m stable).compressed

theorem checkStatus (e : Entry c p s) (a : AtSite c p s t 21)
    (first : t.regs.get? .x10 = some 0#64) :
    ∃ u, Flow c p s t u 21 (if (0#64 : Address) ≠ 0#64 then 25 else 22) := by
  apply control e a 25 22 _ rfl rfl
  intro m eq stable
  have pc : m.regs.get? .PC = some (sitePC c.base 21) :=
    read_prepared eq (by decide) a.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) 10#13 = sitePC c.base 25 := by
    unfold sitePC
    rw [BitVec.add_assoc]
    rfl
  exact KeepOutbound.RISCV64.execute_bne m _ 0#64 0#64 (.Regidx 10) (.Regidx 0) 10 _ pc
    (read10 m _ (read_prepared eq (by decide) first))
    rfl dest (evenSite e _) (e.profile m stable).compressed

def enterCopy (base : Address) (s : Machine) : Machine :=
  put (put (put (prepare base 20 s) .nextPC (callee base)) .x1
    (sequential base 20)) .PC (callee base)

theorem enterCopy_reg {base : Address} {s : Machine} {r : Register}
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterCopy base s).regs.get? r = s.regs.get? r :=
  (read_put_other _ _ _ _ pc).trans ((read_put_other _ _ _ _ ra).trans
    ((read_put_other _ _ _ _ next).trans (prepare_read next)))

theorem callEdge {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (scene : AtSite c p s t 20) :
    ClosedStep c p 20 t (enterCopy c.base t) := by
  refine ⟨wrapper_live e 20 scene.pc, rfl, ?_⟩
  intro writes safe
  let u := applyPeerWrites t writes
  let m := prepare c.base 20 u
  have stable := scene.stable.trans (Stable.peers t writes (fun w member => (safe w member).1))
  have loaded := scene.loaded.peers e writes safe
  have pc : u.regs.get? .PC = some (sitePC c.base 20) := by
    simpa only [u, applyPeerWrites_regs] using scene.pc
  have atPC : m.regs.get? .PC = some (sitePC c.base 20) := (prepare_read (by decide)).trans pc
  have decode := e.profile m (stable.put .nextPC (sequential c.base 20) rfl)
  have target : sitePC c.base 20 + (-35030#21).signExtend 64 = callee c.base := call_target c.base
  have jump := MplexHeader.RISCV64.execute_call m (sitePC c.base 20) (sequential c.base 20)
    (-35030#21) atPC (read_put _ _ _) (target.symm ▸ e.copyTarget) decode.compressed
  rw [target] at jump
  have effect : (QEvent.RISCV64.executeScalar (siteAt 20).scalar).run m =
      .ok (.Retire_Success ()) (put (put m .nextPC (callee c.base)) .x1 (sequential c.base 20)) := jump
  have atNext : (put (put m .nextPC (callee c.base)) .x1 (sequential c.base 20)).regs.get? .nextPC =
      some (callee c.base) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have ran := (e.ready stable loaded 20 pc).retire effect _ atNext
  simpa only [u, m, enterCopy, prepare, put_peers] using ran

def exit (base : Address) (i : Fin 30) (t : Machine) (target : Address) : Machine :=
  put (put (prepare base i t) .nextPC target) .PC target

theorem exitEdge (e : Entry c p s) (last : AtSite c p s t i) (which : i = 27 ∨ i = 29)
    (link : t.regs.get? .x1 = some c.returnPC) :
    ClosedStep c p i t (exit c.base i t c.returnPC) := by
  refine ⟨wrapper_live e i last.pc, by rcases which with rfl | rfl <;> rfl, ?_⟩
  intro writes safe
  obtain ⟨stable, fetch⟩ := peerReady e last writes safe
  let m := prepare c.base i (applyPeerWrites t writes)
  have h : m.regs.get? .x1 = some c.returnPC := by
    unfold m
    rw [prepare_read (by decide), applyPeerWrites_regs, link]
  have profile := e.profile _ (stable.put .nextPC (sequential c.base i) rfl)
  have ex : (executeScalar (siteAt i).scalar).run m =
      .ok (.Retire_Success ()) (put m .nextPC c.returnPC) := by
    have semantics := MplexHeader.RISCV64.execute_saved_return m c.returnPC
      (sequential c.base i) h (read_put _ _ _) e.returnEven profile.compressed profile.noLandingPads
    rcases which with rfl | rfl <;> exact semantics
  have ran := fetch.retire ex c.returnPC (read_put _ _ _)
  simpa only [m, exit, prepare, put_peers] using ran

end Libp2p.OutDrop.RISCV64
