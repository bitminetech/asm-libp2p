import Proofs.ShellInitRISCV64Slot
namespace Libp2p.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

open Libp2p.VarintLength.RISCV64 (patchWord_mem_congr)
open ShellLayout (Params valid stride rounded entriesOffset pollOffset)

def SlotInv (p : Placement) (s : Machine) (base : Address) (state : Args) (old : Machine)
    (n : Nat) (m : Machine) (a : Address) (t : Machine) :=
  Live p s base t 14 ∧ t.regs.get? .x2 = some state.frame ∧
  t.regs.get? .x11 = some state.ctx ∧ t.regs.get? .x15 = some noneSocket ∧
  t.regs.get? .x16 = some a ∧ t.regs.get? .x17 = some (word n) ∧
  a.toNat % 8 = 0 ∧ t.mem = m.mem ∧ Same (Buffer p state) old m

def SlotDone (p : Placement) (s : Machine) (base : Address) (state : Args) (old m t : Machine) :=
  Live p s base t 18 ∧ t.regs.get? .x2 = some state.frame ∧
  t.regs.get? .x11 = some state.ctx ∧ t.regs.get? .x15 = some noneSocket ∧
  t.mem = m.mem ∧ Same (Buffer p state) old m

theorem slotIteration (b : Boundary p s base state stop)

    {n : Nat} {old m : Machine} {a : Word} (limit : n+1 ≤ 65536)
    (span : ShellInit.Span state.ctx state.size.toNat a 8 (n+1))
    (h : SlotInv p s base state old (n+1) m a t) :
    ∃ v, Prefix p base stop state t (slotTrace base a) v ∧
      (if n = 0 then SlotDone p s base state old (store p m a noneSocket) v
       else SlotInv p s base state old n (store p m a noneSocket) (a+8) v) := by
  obtain ⟨l,sp,ctx,sock,addr,cnt,al,mem,same⟩ := h
  obtain ⟨dec,eq⟩ := counter n limit
  rw [BitVec.sub_eq_add_neg] at dec
  have fit : Covers state.ctx state.size.toNat a := by
    simpa [word,Covers,Fits] using span.first (j:=0) (by decide)
  have sl0 : Slot state a := ⟨al,.inr fit⟩
  have next0 := Same.write b (v:=noneSocket) same sl0 fit
  obtain ⟨u,go,live,r2,r11,r15,r16,r17,wrote⟩ :=
    doSlot b l sp ctx sock addr cnt dec sl0
  have written : u.mem = (store p m a noneSocket).mem := by
    refine wrote.trans ?_

    unfold store
    exact patchWord_mem_congr _ _ _ _ mem
  have jump := branch17 b live r17
  by_cases last : n = 0
  · simp only [if_pos last]
    rw [if_neg (show ¬ word n ≠ 0#64 from not_not_intro (eq.mpr last))] at jump
    refine ⟨_,go.append jump,live.fallen rfl,?_,?_,?_,written,next0⟩
    all_goals rw [reg_fallen _ _ _ _ (by decide) (by decide)] <;> assumption
  · simp only [if_neg last]
    rw [if_pos (show word n ≠ 0#64 from fun h => last (eq.mp h))] at jump
    have al' : (a+8).toNat % 8 = 0 := by
      simp only [BitVec.toNat_add]
      change ((a.toNat+8)%2^64)%8 = 0
      omega
    refine ⟨_,go.append jump,live.jumped,?_,?_,?_,?_,?_,al',written,next0⟩
    all_goals rw [reg_jumped _ _ _ _ _ (by decide) (by decide)] <;> assumption

theorem slotLoop (b : Boundary p s base state stop) {old m : Machine} {q : Params}
    (room : Room state.ctx state.size q)
    (h : SlotInv p s base state old 28 m (state.ctx+40) t) :
    ∃ u, Prefix p base stop state t (events (slotTrace base) 8 28 (state.ctx+40)) u ∧
      SlotDone p s base state old (slots (store p) 28 m (state.ctx+40)) u := by
  rw [← slot_scan]
  exact sweep (inv:=SlotInv p s base state old) (done:=SlotDone p s base state old)
    (c:=state.ctx) (len:=state.size.toNat) Prefix.append
    (slotIteration b)
    (by decide) (by decide) room.fixed h

end Libp2p.ShellInit.RISCV64
