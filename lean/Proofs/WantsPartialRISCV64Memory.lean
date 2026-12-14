import Proofs.WantsPartialRISCV64Flags

namespace Libp2p.WantsPartial.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset)
open MplexHeader.RISCV64 (mapped_saved_word)
open ShellPollSet.RISCV64 (patchWord_outside)

set_option maxRecDepth 7500

theorem word_mem {p : Placement} {s t : Machine} {a : Address} (mem : s.mem = t.mem) :
    mappedBytes (p.view s) a 8 = mappedBytes (p.view t) a 8 := by
  simp only [Discv5.RISCV64.LinuxRAM.Placement.view, mem]

theorem slotApart {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    (i j : Fin 6) (different : i ≠ j) :
    ∀ m < 8, ∀ n < 8, p.physical (c.slot i.val + BitVec.ofNat 64 m) ≠
      p.physical (c.slot j.val + BitVec.ofNat 64 n) := by
  intro m hm n hn
  have valid : c.frame.Valid := e.valid c.frame (by simp [Call.regions])
  apply e.frameInjective _ _ (slotSpan valid i m hm) (slotSpan valid j n hn)
  unfold Call.slot
  rw [address_offset, address_offset]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj c.frameBase).mp eq)
  have ilim := i.isLt
  have jlim := j.isLt
  have ine : i.val ≠ j.val := fun h => different (Fin.ext h)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i.val + m < 2^64),
    Nat.mod_eq_of_lt (by omega : 8 * j.val + n < 2^64)] at same
  omega

theorem writeSlot {c : Call} {p : Placement} {s : Machine}
    (e : Entry c p s) (i : Fin 6) (m : Machine) (v : Address) :
    mappedBytes (p.view (patchWord m (p.physical (c.slot i.val)) v)) (c.slot i.val) 8 = v :=
  mapped_saved_word _ _ _ _ (e.contiguous _ (slot_permitted c i))

theorem preserveSlot {c : Call} {p : Placement} {s : Machine}
    (e : Entry c p s) (i j : Fin 6) (distinct : i ≠ j) (m : Machine) (v : Address) :
    mappedBytes (p.view (patchWord m (p.physical (c.slot j.val)) v))
      (c.slot i.val) 8 = mappedBytes (p.view m) (c.slot i.val) 8 :=
  e.unchanged (slot_permitted c j) v (slotApart e i j distinct)

def flagsMem (c : Call) (p : Placement) (s : Machine) : Machine :=
  patchWord (prefixMemory c p s) (p.physical (c.slot 4)) c.flagsInput.result

theorem flagsStateWord {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (flagsMem c p s)) (c.slot 1) 8 = c.state :=
  (preserveSlot e 1 4 (by decide) _ _).trans ((preserveSlot e 1 3 (by decide) _ _).trans
    ((preserveSlot e 1 2 (by decide) _ _).trans (writeSlot e 1 _ _)))

theorem flagsQueryWord {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (flagsMem c p s)) (c.slot 2) 8 = c.query :=
  (preserveSlot e 2 4 (by decide) _ _).trans ((preserveSlot e 2 3 (by decide) _ _).trans
    (writeSlot e 2 _ _))

theorem flags_word {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    {a : Address} (memory : t.mem = (flagsMem c p s).mem)
    (r : Region) (separate : physicalApart p c.frame r) (within : Span r a 8) :
    mappedBytes (p.view t) a 8 = c.input.read a := by
  refine (word_mem memory).trans ?_
  apply Eq.trans _ (input_word e (t := prefixMemory c p s) rfl r separate within)
  exact e.unchanged (slot_permitted c 4) _ (fun i hi j hj eq =>
    separate _ (slotSpan (e.valid _ (by simp [Call.regions])) 4 j hj) _ (within i hi) eq.symm)

end Libp2p.WantsPartial.RISCV64
