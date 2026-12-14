import Proofs.KeepOutboundRISCV64Memory

namespace Libp2p.KeepOutbound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement

open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 83}


def slotOf (k : Fin 13) : Fin 16 := ⟨k.val, by omega⟩
def spillSite (n : Nat) : Fin 83 := Fin.ofNat 83 (n+1)
def spillMem (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address) (n : Nat) :=
  ((List.finRange 13).take n).foldl (fun t k => patchWord t (p.physical (c.slot (slotOf k))) (saved k)) s

theorem spillNext (c : Call) (p : Mapping) (s : Machine) (saved : Fin 13 → Address) (k : Fin 13) :
    spillMem c p s saved (k.val+1) =
      patchWord (spillMem c p s saved k.val) (p.physical (c.slot (slotOf k))) (saved k) := by
  have cut : ∀ l : Fin 13, (List.finRange 13).take (l.val+1) =
      (List.finRange 13).take l.val ++ [l] := by decide +kernel
  rw [spillMem,cut,List.foldl_append]
  rfl

structure Saving (c : Call) (p : Mapping) (s t : Machine) (saved : Fin 13 → Address) (n : Nat) : Prop where
  atPC : Live c p s t (spillSite n)
  sp : GPR.x2.get t c.frame
  array : GPR.x10.get t c.array
  limits : GPR.x11.get t c.limits
  state : GPR.x12.get t c.state
  regs : regsKnown t saved
  mem : t.mem = (spillMem c p s saved n).mem

theorem alloc (e : Entry c p s saved) :
    ∃ t, ClosedStep c p 0 s t ∧ Saving c p s t saved 0 := by
  have live : Live c p s s 0 := ⟨Stable.refl _ _,e.code,by simpa [sitePC,show (siteAt 0).offset = 0 from rfl] using e.pc⟩
  let t := advance c.base 0 s .x2 c.frame
  have sub : c.stack + (-128#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg]
    rfl
  refine ⟨t,closed_addi e live .x2 .x2 (-128) rfl e.stack sub rfl,
    live_advance live _ _ rfl,advance_get _ _ _ _ _,advance_keeps (by decide) e.array,advance_keeps (by decide) e.limits,
    advance_keeps (by decide) e.state,?_,rfl⟩
  intro k
  have apart : ∀ l : Fin 13, (frameReg l).reg ≠ GPR.x2.reg := by decide +kernel
  exact advance_keeps (apart k) (e.saved k)

theorem spillOne (e : Entry c p s saved) (k : Fin 13) (h : Saving c p s t saved k.val) :
    ∃ u, ClosedStep c p (spillSite k.val) t u ∧ Saving c p s u saved (k.val+1) := by
  let d (l : Fin 13) := BitVec.ofNat 12 (l.val * 8)
  have sign : ∀ l : Fin 13, (d l).signExtend 64 = BitVec.ofNat 64 (l.val * 8) := by unfold d;decide +kernel
  have addr : c.frame + (d k).signExtend 64 = c.slot (slotOf k) := by rw [sign]; rfl
  have shape : ∀ l : Fin 13, (siteAt (spillSite l.val)).scalar =
      .STORE (d l,.Regidx (frameReg l).idx,.Regidx 2,8) := by
    intro l
    have choices : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
        l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have next : ∀ l : Fin 13, (siteAt (spillSite l.val)).offset +
      (siteAt (spillSite l.val)).encoding.width = (siteAt (spillSite (l.val+1))).offset := by
    intro l
    have choices : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have event : (eventAt c (spillSite k.val)).data = some (true,c.slot (slotOf k),8) := by
    have choices : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 := by omega
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have grant : Writable c (c.slot (slotOf k)) := ⟨_,rfl⟩
  refine ⟨_,closed_store e h.atPC (frameReg k) .x2 (d k) (shape k) h.sp addr grant
    (slot_aligned e _) (h.regs k) event,live_store e h.atPC grant _ (next k),
    store_keeps h.sp,store_keeps h.array,store_keeps h.limits,store_keeps h.state,fun l => store_keeps (h.regs l),?_⟩
  rw [spillNext]
  exact patchWord_mem_congr _ _ _ _ h.mem

theorem save (e : Entry c p s saved) :
    ∃ t, Prefix c p s (([0,1,2,3,4,5,6,7,8,9,10,11,12,13] : List (Fin 83)).map (eventAt c)) t ∧ Saving c p s t saved 13 := by
  obtain ⟨t0,a0,h0⟩ := alloc e
  obtain ⟨t1,a1,h1⟩ := spillOne e 0 h0
  obtain ⟨t2,a2,h2⟩ := spillOne e 1 h1
  obtain ⟨t3,a3,h3⟩ := spillOne e 2 h2
  obtain ⟨t4,a4,h4⟩ := spillOne e 3 h3
  obtain ⟨t5,a5,h5⟩ := spillOne e 4 h4
  obtain ⟨t6,a6,h6⟩ := spillOne e 5 h5
  obtain ⟨t7,a7,h7⟩ := spillOne e 6 h6
  obtain ⟨t8,a8,h8⟩ := spillOne e 7 h7
  obtain ⟨t9,a9,h9⟩ := spillOne e 8 h8
  obtain ⟨t10,a10,h10⟩ := spillOne e 9 h9
  obtain ⟨t11,a11,h11⟩ := spillOne e 10 h10
  obtain ⟨t12,a12,h12⟩ := spillOne e 11 h11
  obtain ⟨t13,a13,h13⟩ := spillOne e 12 h12
  exact ⟨t13,.next a0 (.next a1 (.next a2 (.next a3 (.next a4 (.next a5 (.next a6 (.next a7 (.next a8 (.next a9 (.next a10 (.next a11 (.next a12 (.next a13 (.nil _)))))))))))))),h13⟩

end Libp2p.KeepOutbound.RISCV64
