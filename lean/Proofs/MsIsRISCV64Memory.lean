import Proofs.MsIsRISCV64Stores

namespace Libp2p.MsIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset)
open MplexHeader.RISCV64 (mapped_saved_word mapped_equal physicalApart)
open ShellPollSet.RISCV64 (patchWord_outside)

set_option maxRecDepth 7500
set_option maxHeartbeats 5500000

theorem word_mem {p : Placement} {s t : Machine} {a : Address} (mem : s.mem = t.mem) :
    mappedBytes (p.view s) a 8 = mappedBytes (p.view t) a 8 := by
  simp only [Placement.view, mem]

theorem slotSpan {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) (i : Fin 10) :
    Span c.frame (c.slot i.val) 8 := by
  intro j hj
  rw [Call.slot, address_offset]
  exact region_contains_offset c.frame (frame_valid e) _ (by
    change 8 * i.val + j < 80
    have := i.isLt
    omega)

theorem slotApart {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    (i j : Fin 10) (d : i ≠ j) :
    ∀ m < 8, ∀ n < 8, p.physical (c.slot i.val + BitVec.ofNat 64 m) ≠
      p.physical (c.slot j.val + BitVec.ofNat 64 n) := by
  intro m hm n hn
  apply e.injectiveFrame _ _ (slotSpan e i m hm) (slotSpan e j n hn)
  rw [Call.slot, Call.slot, address_offset, address_offset]
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj c.stackBase).mp eq)
  have iBound := i.isLt
  have jBound := j.isLt
  have diff : i.val ≠ j.val := fun eq => d (Fin.ext eq)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * i.val + m < 2^64),
    Nat.mod_eq_of_lt (by omega : 8 * j.val + n < 2^64)] at same
  omega

theorem writeSlot {c : Call} {p : Placement} {s : Machine}
    (e : Entry c p s) (i : Fin 10) (m : Machine) (v : Address) :
    mappedBytes (p.view (patchWord m (p.physical (c.slot i.val)) v)) (c.slot i.val) 8 = v :=
  mapped_saved_word _ _ _ _ (e.contiguous _ (slot_permitted c i))

theorem keepWord {c : Call} {p : Placement} {s : Machine} (e : Entry c p s)
    {written read : Address} (allowed : c.writable written)
    (apart : ∀ i < 8, ∀ j < 8,
      p.physical (read + BitVec.ofNat 64 i) ≠ p.physical (written + BitVec.ofNat 64 j))
    (m : Machine) (v : Address) :
    mappedBytes (p.view (patchWord m (p.physical written) v)) read 8 =
      mappedBytes (p.view m) read 8 := by
  apply mapped_equal
  intro i hi
  change ((patchWord m (p.physical written) v).mem[(p.physical (read + BitVec.ofNat 64 i)).toNat]?).getD 0 =
    (m.mem[(p.physical (read + BitVec.ofNat 64 i)).toNat]?).getD 0
  rw [patchWord_outside]
  intro j hj
  rw [← e.contiguous written allowed j hj]
  exact apart i hi j hj

theorem preserveSlot {c : Call} {p : Placement} {s : Machine}
    (e : Entry c p s) (i j : Fin 10) (distinct : i ≠ j) (m : Machine) (v : Address) :
    mappedBytes (p.view (patchWord m (p.physical (c.slot j.val)) v)) (c.slot i.val) 8 =
      mappedBytes (p.view m) (c.slot i.val) 8 :=
  keepWord e (slot_permitted c j) (slotApart e i j distinct) m v

theorem outputApart {c : Call} {p : Placement} {s : Machine}
    (e : Entry c p s) : physicalApart p c.frame c.outputRegion :=
  e.framePrivate _ (by simp)

theorem initialWrite {c : Call} {p : Placement} {s : Machine} (e : Entry c p s) :
    mappedBytes (p.view (patchWord (patchWord s (p.physical (c.slot 8)) c.returnPC) (p.physical c.out) 0))
      (c.slot 8) 8 = c.returnPC := by
  refine (keepWord e (Or.inr rfl) ?_ _ _).trans (writeSlot e 8 s c.returnPC)
  intro i hi j hj
  exact outputApart e _ (slotSpan e 8 i hi) _ (region_contains_offset _ (output_valid e) j hj)

theorem savedLink {c : Call} {p : Placement} {s t : Machine} (e : Entry c p s)
    (memory : t.mem = (patchWords p (patchWord (patchWord s (p.physical (c.slot 8)) c.returnPC)
      (p.physical c.out) 0) (jobWrites c)).mem) :
    mappedBytes (p.view t) (c.slot 8) 8 = c.returnPC := by
  rw [word_mem (p := p) (s := t) (t := patchWords p
    (patchWord (patchWord s (p.physical (c.slot 8)) c.returnPC) (p.physical c.out) 0) (jobWrites c))
    (a := c.slot 8) memory]
  simp only [patchWords, jobWrites, List.foldl_cons, List.foldl_nil]
  rw [(show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 7)) v)) (c.slot 8) 8 = mappedBytes (p.view m) (c.slot 8) 8 from preserveSlot e 8 7 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 6)) v)) (c.slot 8) 8 = mappedBytes (p.view m) (c.slot 8) 8 from preserveSlot e 8 6 (by decide)),
    (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 5)) v)) (c.slot 8) 8 = mappedBytes (p.view m) (c.slot 8) 8 from preserveSlot e 8 5 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 4)) v)) (c.slot 8) 8 = mappedBytes (p.view m) (c.slot 8) 8 from preserveSlot e 8 4 (by decide)),
    (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 3)) v)) (c.slot 8) 8 = mappedBytes (p.view m) (c.slot 8) 8 from preserveSlot e 8 3 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 2)) v)) (c.slot 8) 8 = mappedBytes (p.view m) (c.slot 8) 8 from preserveSlot e 8 2 (by decide))]
  exact initialWrite e

theorem descriptorWords {c : Call} {p : Placement} {s t initial : Machine} (e : Entry c p s)
    (memory : t.mem = (patchWords p initial (jobWrites c)).mem) :
    mappedBytes (p.view t) (c.slot 2) 8 = 136 ∧
      mappedBytes (p.view t) (c.slot 3) 8 = c.header ∧
      mappedBytes (p.view t) (c.slot 4) 8 = c.count ∧
      mappedBytes (p.view t) (c.slot 5) 8 = 0 ∧
      mappedBytes (p.view t) (c.slot 6) 8 = c.held-c.header ∧
      mappedBytes (p.view t) (c.slot 7) 8 = c.count := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [word_mem (p := p) (s := t) (t := patchWords p initial (jobWrites c)) (a := c.slot 2) memory]
    simp only [patchWords, jobWrites, List.foldl_cons, List.foldl_nil]
    rw [(show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 7)) v)) (c.slot 2) 8 = mappedBytes (p.view m) (c.slot 2) 8 from preserveSlot e 2 7 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 6)) v)) (c.slot 2) 8 = mappedBytes (p.view m) (c.slot 2) 8 from preserveSlot e 2 6 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 5)) v)) (c.slot 2) 8 = mappedBytes (p.view m) (c.slot 2) 8 from preserveSlot e 2 5 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 4)) v)) (c.slot 2) 8 = mappedBytes (p.view m) (c.slot 2) 8 from preserveSlot e 2 4 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 3)) v)) (c.slot 2) 8 = mappedBytes (p.view m) (c.slot 2) 8 from preserveSlot e 2 3 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 2)) v)) (c.slot 2) 8 = v from writeSlot e 2)]
  · rw [word_mem (p := p) (s := t) (t := patchWords p initial (jobWrites c)) (a := c.slot 3) memory]
    simp only [patchWords, jobWrites, List.foldl_cons, List.foldl_nil]
    rw [(show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 7)) v)) (c.slot 3) 8 = mappedBytes (p.view m) (c.slot 3) 8 from preserveSlot e 3 7 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 6)) v)) (c.slot 3) 8 = mappedBytes (p.view m) (c.slot 3) 8 from preserveSlot e 3 6 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 5)) v)) (c.slot 3) 8 = mappedBytes (p.view m) (c.slot 3) 8 from preserveSlot e 3 5 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 4)) v)) (c.slot 3) 8 = mappedBytes (p.view m) (c.slot 3) 8 from preserveSlot e 3 4 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 3)) v)) (c.slot 3) 8 = v from writeSlot e 3)]
  · rw [word_mem (p := p) (s := t) (t := patchWords p initial (jobWrites c)) (a := c.slot 4) memory]
    simp only [patchWords, jobWrites, List.foldl_cons, List.foldl_nil]
    rw [(show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 7)) v)) (c.slot 4) 8 = mappedBytes (p.view m) (c.slot 4) 8 from preserveSlot e 4 7 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 6)) v)) (c.slot 4) 8 = mappedBytes (p.view m) (c.slot 4) 8 from preserveSlot e 4 6 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 5)) v)) (c.slot 4) 8 = mappedBytes (p.view m) (c.slot 4) 8 from preserveSlot e 4 5 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 4)) v)) (c.slot 4) 8 = v from writeSlot e 4)]
  · rw [word_mem (p := p) (s := t) (t := patchWords p initial (jobWrites c)) (a := c.slot 5) memory]
    simp only [patchWords, jobWrites, List.foldl_cons, List.foldl_nil]
    rw [(show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 7)) v)) (c.slot 5) 8 = mappedBytes (p.view m) (c.slot 5) 8 from preserveSlot e 5 7 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 6)) v)) (c.slot 5) 8 = mappedBytes (p.view m) (c.slot 5) 8 from preserveSlot e 5 6 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 5)) v)) (c.slot 5) 8 = v from writeSlot e 5)]
  · rw [word_mem (p := p) (s := t) (t := patchWords p initial (jobWrites c)) (a := c.slot 6) memory]
    simp only [patchWords, jobWrites, List.foldl_cons, List.foldl_nil]
    rw [(show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 7)) v)) (c.slot 6) 8 = mappedBytes (p.view m) (c.slot 6) 8 from preserveSlot e 6 7 (by decide)), (show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 6)) v)) (c.slot 6) 8 = v from writeSlot e 6)]
  · rw [word_mem (p := p) (s := t) (t := patchWords p initial (jobWrites c)) (a := c.slot 7) memory]
    simp only [patchWords, jobWrites, List.foldl_cons, List.foldl_nil]
    rw [(show ∀ m v, mappedBytes (p.view (patchWord m (p.physical (c.slot 7)) v)) (c.slot 7) 8 = v from writeSlot e 7)]

end Libp2p.MsIs.RISCV64
