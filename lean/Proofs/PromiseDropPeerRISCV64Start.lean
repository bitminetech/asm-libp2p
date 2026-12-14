import Proofs.PromiseDropPeerRISCV64Data
import Proofs.PromiseDropPeerRISCV64Arithmetic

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

structure LoopAt (c : Call) (p : Mapping) (s t : Machine) (a : Address) (k : Nat) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base (if k = 0 then 11 else 5))
  key : t.regs.get? .x15 = some c.key
  pointer : t.regs.get? .x11 = some a
  vacantReg : t.regs.get? .x13 = some vacant
  count : t.regs.get? .x10 = some (BitVec.ofNat 64 k)

theorem enter (e : Entry c p s) :
    ∃ t, ClosedRun c p (prefixTrace c) s t ∧ LoopAt c p s t c.table capacity ∧ t.mem = s.mem := by
  have at0 : s.regs.get? .PC = some (sitePC c.base 0) := by
    change _ = some (c.base + 0#64)
    rw [BitVec.add_zero]; exact e.pc
  obtain ⟨t0,r0,st0,l0,pc0,m0,key,k0⟩ :=
    loadAt0 e (Stable.refl p s) ⟨e.wrapper⟩ at0 e.inputArg e.queryWord
  have state0 := (k0 .x10 (by decide) (by decide) (by decide)).trans e.stateArg
  have word : mappedBytes (p.view t0) c.header 8 = BitVec.ofNat 64 c.offset := by
    have same : p.view t0 = p.view s := by simp only [Placement.view,m0]
    rw [same,e.headerWord]
  obtain ⟨t1,r1,st1,l1,pc1,m1,off,k1⟩ := loadAt1 e st0 l0 pc0 state0 word
  obtain ⟨t2,r2,st2,l2,pc2,m2,ptr,k2⟩ := arithAt2 e st1 l1 pc1 off
    ((k1 .x10 (by decide) (by decide) (by decide)).trans state0)
  obtain ⟨t3,r3,st3,l3,pc3,m3,count,k3⟩ := arithAt3 e st2 l2 pc2
  obtain ⟨t4,r4,st4,l4,pc4,m4,empty,k4⟩ := arithAt4 e st3 l3 pc3
  refine ⟨t4,.next r0 (.next r1 (.next r2 (.next r3 (.next r4 (.done _))))),
    ⟨st4,l4,pc4,?_,?_,empty,?_⟩,m4.trans (m3.trans (m2.trans (m1.trans m0)))⟩
  · rw [k4 _ (by decide) (by decide) (by decide),k3 _ (by decide) (by decide) (by decide),
      k2 _ (by decide) (by decide) (by decide),k1 _ (by decide) (by decide) (by decide),key]
  · rw [k4 _ (by decide) (by decide) (by decide),k3 _ (by decide) (by decide) (by decide),ptr]
  · rw [k4 _ (by decide) (by decide) (by decide),count]

theorem leave (e : Entry c p s) {a : Address} (h : LoopAt c p s t a 0) :
    ∃ u, ClosedRun c p [event c 11] t u ∧ Stable p s u ∧ u.regs.get? .PC = some c.returnPC ∧
      u.regs.get? .x10 = some status ∧ u.mem = t.mem := by
  let m := prepare c.base 11 t
  let j := put m .nextPC c.returnPC
  let u := put j .PC c.returnPC
  have sm : Stable p s m := h.stable.put .nextPC _ rfl
  have linkM := (sm.registers .x1 rfl).trans e.link
  have ret : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      (QEvent.RISCV64.executeScalar (siteAt 11).scalar).run (applyPeerWrites m writes) =
      .ok (.Retire_Success ()) (applyPeerWrites j writes) := by
    intro writes safe
    have profW := e.profile _ (sm.trans (Stable.peers m writes (fun w hw => (safe w hw).1)))
    unfold j
    rw [← peerPut]
    exact Decay.RISCV64.execute_return _ c.returnPC (sequential c.base 11)
      (by rw [applyPeerWrites_regs,linkM]) (by rw [applyPeerWrites_regs]; exact read_put _ _ _)
      e.returnEven profW.compressed profW.noLandingPads
  have last : ClosedStep c p t u (event c 11) :=
    e.closedRetire h.stable h.loaded 11 h.pc ret _ (read_put _ _ _)
  refine ⟨u,.next last (.done _),(sm.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,rfl⟩
  unfold u j
  rw [read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC),
    read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)]
  exact (prepareRead (by decide)).trans h.count

end Libp2p.PromiseDropPeer.RISCV64
