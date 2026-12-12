import Proofs.QCloseRISCV64Setup

namespace Libp2p.QClose.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset)
open MplexHeader.RISCV64 (mapped_saved_word)
open ShellPollSet.RISCV64 (patchWord_outside)

set_option maxRecDepth 7500

theorem word_mem {p : Mapping} {s t : Machine} {a : Address} (mem : s.mem = t.mem) :
    mappedBytes (p.view s) a 8 = mappedBytes (p.view t) a 8 := by
  simp only [Discv5.RISCV64.LinuxRAM.Placement.view, mem]

theorem span_slot (c : Call) (i j : Nat) :
    c.slot i + BitVec.ofNat 64 j = c.slot (i + j) :=
  address_offset _ _ _

theorem slotApart {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s)
    {i j : Nat} (a : i+8 ≤ 48) (b : j+8 ≤ 48) (d : i+8 ≤ j ∨ j+8 ≤ i) :
    ∀ m < 8, ∀ n < 8, p.physical (c.slot i + BitVec.ofNat 64 m) ≠
      p.physical (c.slot j + BitVec.ofNat 64 n) := by
  intro m hm n hn
  apply e.injectiveFrame _ _ (slotSpan e.frameValid i a m hm) (slotSpan e.frameValid j b n hn)
  rw [span_slot, span_slot]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj c.frameBase).mp eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i+m < 2^64),
    Nat.mod_eq_of_lt (by omega : j+n < 2^64)] at same
  omega

theorem writeSlot {c : Call} {p : Mapping} {s : Machine}
    (e : Entry c p s) (i : Fin 6) (m : Machine) (v : Address) :
    mappedBytes (p.view (patchWord m (p.physical (c.slot ((8 : Nat) * i.val))) v))
      (c.slot ((8 : Nat) * i.val)) 8 = v :=
  mapped_saved_word _ _ _ _ (e.contiguous _ (slot_permitted c i))

theorem preserveSlot {c : Call} {p : Mapping} {s : Machine}
    (e : Entry c p s) (i j : Fin 6) (distinct : i ≠ j) (m : Machine) (v : Address) :
    mappedBytes (p.view (patchWord m (p.physical (c.slot ((8 : Nat) * j.val))) v))
      (c.slot ((8 : Nat) * i.val)) 8 = mappedBytes (p.view m) (c.slot ((8 : Nat) * i.val)) 8 := by
  apply e.unchanged (slot_permitted c j)
  have left := i.isLt
  have right := j.isLt
  have different : i.val ≠ j.val := fun h => distinct (Fin.ext h)
  exact slotApart e (by omega) (by omega) (by omega)

theorem requestKind {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (ready : CallReady c p s t) : mappedBytes (p.view t) (c.slot 8) 8 = kind :=
  (word_mem ready.memory).trans
    ((preserveSlot e 1 2 (by decide) _ _).trans (writeSlot e 1 _ _))

theorem requestSize {c : Call} {p : Mapping} {s t : Machine} (e : Entry c p s)
    (ready : CallReady c p s t) : mappedBytes (p.view t) (c.slot 16) 8 = BitVec.ofNat 64 size :=
  (word_mem ready.memory).trans (writeSlot e 2 _ _)

theorem state_after_stack {c : Call} {p : Mapping} {s : Machine}
    (e : Entry c p s) (i : Nat) (within : i + 8 ≤ c.request.header.size.toNat) :
    mappedBytes (p.view (stackWrites c p s)) (c.queue i) 8 = mappedBytes (p.view s) (c.queue i) 8 := by
  have isolated (slot : Fin 6) (seed : Machine) (v : Address) :
      mappedBytes (p.view (patchWord seed (p.physical (c.slot ((8 : Nat) * slot.val))) v)) (c.queue i) 8 =
        mappedBytes (p.view seed) (c.queue i) 8 := by
    apply e.unchanged (slot_permitted c slot)
    intro j hj k hk eq
    have inState : c.state.Contains (c.queue i + BitVec.ofNat 64 j) := by
      unfold Call.queue
      rw [address_offset]
      exact region_contains_offset _ e.stateValid _ (by change i + j < c.request.header.size.toNat; omega)
    exact e.frameState _ (slotSpan e.frameValid _ (by have := slot.isLt; omega) k hk) _ inState eq.symm
  exact (isolated 2 _ _).trans ((isolated 1 _ _).trans ((isolated 5 _ _).trans
    ((isolated 4 _ _).trans (isolated 0 _ _))))

theorem consumed_link {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (stackWrites c p s)) (c.slot 0) 8 = c.returnPC :=
  (preserveSlot e 0 2 (by decide) _ _).trans ((preserveSlot e 0 1 (by decide) _ _).trans
    ((preserveSlot e 0 5 (by decide) _ _).trans ((preserveSlot e 0 4 (by decide) _ _).trans
      (writeSlot e 0 _ _))))

theorem saved_state {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (stackWrites c p s)) (c.slot 32) 8 = c.events :=
  (preserveSlot e 4 2 (by decide) _ _).trans ((preserveSlot e 4 1 (by decide) _ _).trans
    ((preserveSlot e 4 5 (by decide) _ _).trans (writeSlot e 4 _ _)))

theorem saved_connection {c : Call} {p : Mapping} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (stackWrites c p s)) (c.slot 40) 8 = c.request.connection :=
  (preserveSlot e 5 2 (by decide) _ _).trans ((preserveSlot e 5 1 (by decide) _ _).trans
    (writeSlot e 5 _ _))

end Libp2p.QClose.RISCV64
