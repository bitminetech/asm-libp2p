import Proofs.ShellPollSetRISCV64Boundary
import Proofs.OutDropRISCV64Reject

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

open VarintLength.RISCV64 (address_offset)

def Call.savedWord (c : Call) (k : Fin 10) : Address :=
  match k.val with
  | 0 => 1
  | 2 => 768
  | 3 => c.countWord
  | 5 | 8 => BitVec.ofNat 64 (c.length - c.count)
  | 7 => c.state
  | 9 => c.returnPC
  | _ => 0

theorem slotWritable (c : Call) (k : Fin 10) : c.writable (c.slot k.val) := .inr ⟨k,rfl⟩

theorem apartSlots (e : Entry c p s) {k l : Fin 10} (apart : k ≠ l) :
    ∀ x < 8, ∀ y < 8, p.physical (c.slot k.val + BitVec.ofNat 64 x) ≠
      p.physical (c.slot l.val) + BitVec.ofNat 64 y := by
  intro x hx y hy eq
  rw [← e.contiguous _ (.inl (slotWritable c l)) y hy] at eq
  have same := e.injective c.frame (by simp) _ _
    (slotSpan e.frameValid k x hx) (slotSpan e.frameValid l y hy) eq
  unfold Call.slot at same
  rw [address_offset, address_offset, BitVec.add_right_inj] at same
  have nat := congrArg BitVec.toNat same
  have left : 8 * k.val + x < 2^64 := by omega
  have right : 8 * l.val + y < 2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt left, Nat.mod_eq_of_lt right] at nat
  exact apart (Fin.ext (by omega))

structure Saved (c : Call) (p : Placement) (s t : Machine) (filled : List (Fin 10)) : Prop where
  outside : ∀ a : Address, (∀ v, c.frame.Contains v → a ≠ p.physical v) →
    t.mem[a.toNat]? = s.mem[a.toNat]?
  words : ∀ k ∈ filled, mappedBytes (p.view t) (c.slot k.val) 8 = c.savedWord k

variable {filled : List (Fin 10)}

theorem Saved.transfer (h : Saved c p s t filled) (mem : u.mem = t.mem) :
    Saved c p s u filled := by
  refine ⟨fun a away => ?_, ?_⟩
  · rw [mem, h.outside a away]
  · rw [sameView p mem]
    exact h.words

theorem Saved.save (e : Entry c p s) (h : Saved c p s t filled) (i : Fin 30) (k : Fin 10) :
    Saved c p s (storeAdvanced p c.base i t (c.slot k.val) (c.savedWord k)) (k :: filled) := by
  have cont := e.contiguous _ (.inl (slotWritable c k))
  refine ⟨?_, ?_⟩
  · intro a away
    rw [stored_mem, ShellPollSet.RISCV64.patchWord_outside, h.outside a away]
    intro j hj
    rw [← cont j hj]
    exact away _ (slotSpan e.frameValid k j hj)
  · intro l mem
    rw [sameView p (stored_mem _ _)]
    by_cases eq : l = k
    · subst l
      exact MplexHeader.RISCV64.mapped_saved_word p t _ _ cont
    · refine (MplexHeader.RISCV64.mapped_outside_word p t _ (c.savedWord k) _ (apartSlots e eq)).trans ?_
      exact h.words l ((List.mem_cons.mp mem).resolve_left eq)

end Libp2p.OutDrop.RISCV64
