import Proofs.QAckedRISCV64Saved

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


def loadSite (n : Nat) : Fin 48 := Fin.ofNat 48 (33+n)

structure Restoring (c : Call) (p : Mapping) (s t : Machine) (saved : Fin 13 → Address) (n : Nat) : Prop where
  live : Live c p s t (loadSite n)
  sp : GPR.x2.get t c.frame
  zero : GPR.x10.get t (0#64)
  regs : ∀ k : Fin 13, k.val < n → (frameReg k).get t (saved k)
  mem : t.mem = (referenceState c p s saved).mem

theorem restoreOne (e : Entry c p s saved) (k : Fin 13) (h : Restoring c p s t saved k.val) :
    ∃ u, ClosedStep c p (loadSite k.val) t u ∧ Restoring c p s u saved (k.val+1) := by
  let d (l : Fin 13) := BitVec.ofNat 12 (l.val * 8)
  have sign : ∀ l : Fin 13, (d l).signExtend 64 = BitVec.ofNat 64 (l.val * 8) := by unfold d;decide +kernel
  have addr : c.frame + (d k).signExtend 64 = c.slot (slotOf k) := by rw [sign];rfl
  have shape : ∀ l : Fin 13, (siteAt (loadSite l.val)).scalar =
      .LOAD (d l,.Regidx 2,.Regidx (frameReg l).idx,false,8) := by
    intro l
    have choices : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have next : ∀ l : Fin 13, (siteAt (loadSite l.val)).offset +
      (siteAt (loadSite l.val)).encoding.width = (siteAt (loadSite (l.val+1))).offset := by
    intro l
    have choices : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have event : (eventAt c (loadSite k.val)).data = some (false,c.slot (slotOf k),8) := by
    have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have cell : word p t (c.slot (slotOf k)) = saved k :=
    (sameData h.mem p _ _).trans (finalSaved e k)
  have avoid : ∀ l : Fin 13, GPR.x2.reg ≠ (frameReg l).reg ∧ GPR.x10.reg ≠ (frameReg l).reg := by decide +kernel
  refine ⟨_,closed_load e h.live .x2 (frameReg k) (d k) (shape k) h.sp addr (.inl (slot_span e _))
    (slot_aligned e _) cell event,live_advance h.live _ _ (next k),advance_keeps (avoid k).1 h.sp,
    advance_keeps (avoid k).2 h.zero,?_,h.mem⟩
  intro l hl
  by_cases eq : l = k
  · rw [eq]; exact advance_get _ _ _ _ _
  · have apart : ∀ a b : Fin 13, a ≠ b → (frameReg a).reg ≠ (frameReg b).reg := by decide +kernel
    exact advance_keeps (apart l k eq) (h.regs l (by omega))

theorem restoreAll (e : Entry c p s saved) (h0 : Restoring c p s t saved 0) :
    ∃ u, Prefix c p t (([33,34,35,36,37,38,39,40,41,42,43,44,45] : List (Fin 48)).map (eventAt c)) u ∧
      Restoring c p s u saved 13 := by
  obtain ⟨t1,a0,h1⟩ := restoreOne e 0 h0
  obtain ⟨t2,a1,h2⟩ := restoreOne e 1 h1
  obtain ⟨t3,a2,h3⟩ := restoreOne e 2 h2
  obtain ⟨t4,a3,h4⟩ := restoreOne e 3 h3
  obtain ⟨t5,a4,h5⟩ := restoreOne e 4 h4
  obtain ⟨t6,a5,h6⟩ := restoreOne e 5 h5
  obtain ⟨t7,a6,h7⟩ := restoreOne e 6 h6
  obtain ⟨t8,a7,h8⟩ := restoreOne e 7 h7
  obtain ⟨t9,a8,h9⟩ := restoreOne e 8 h8
  obtain ⟨t10,a9,h10⟩ := restoreOne e 9 h9
  obtain ⟨t11,a10,h11⟩ := restoreOne e 10 h10
  obtain ⟨t12,a11,h12⟩ := restoreOne e 11 h11
  obtain ⟨t13,a12,h13⟩ := restoreOne e 12 h12
  exact ⟨t13,.next a0 (.next a1 (.next a2 (.next a3 (.next a4 (.next a5 (.next a6 (.next a7 (.next a8 (.next a9 (.next a10 (.next a11 (.next a12 (.nil _))))))))))))),h13⟩

end Libp2p.QAcked.RISCV64
