import Proofs.QEvDropRISCV64Scan

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

def amount (c : Call) := BitVec.ofNat 64 (byteCount (remaining c.records c.accepted))
def origin (c : Call) := BitVec.ofNat 64 (partOffset + removed c.records c.accepted)

def field (c : Call) (k : Fin 6) : Address :=
  match k.val with
  | 0 => 1
  | 1 => 0
  | 2 => 262168
  | 3 => origin c
  | 4 => 24
  | _ => amount c

def Outside (c : Call) (p : Placement) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ v, c.frame.Contains v → p.physical v ≠ a) →
    (∀ v, c.state.Contains v → p.physical v ≠ a) → t.mem[a.toNat]? = s.mem[a.toNat]?

structure Saved (c : Call) (p : Placement) (s t : Machine) (ks : List (Fin 6)) : Prop where
  link : mappedBytes (p.view t) (c.slot 72) 8 = c.returnPC
  words : ∀ k ∈ ks, mappedBytes (p.view t) (c.slot (8*k.val)) 8 = field c k
  count : mappedBytes (p.view t) (c.queue 16) 8 = amount c
  rest : ∀ a, ¬c.frame.Contains a → ¬(⟨c.queue 16,8⟩ : Region).Contains a →
    (p.view t).byteAt a = (p.view s).byteAt a
  outside : Outside c p s t

variable {ks : List (Fin 6)}

theorem Saved.transfer (h : Saved c p s t ks) (mem : u.mem = t.mem) : Saved c p s u ks := by
  have view := sameView p mem
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [view,h.link]
  · rw [view]; exact h.words
  · rw [view,h.count]
  · rw [view]; exact h.rest
  · intro a clear disjoint
    rw [mem,h.outside a clear disjoint]

theorem slotWritable (c : Call) (k : Fin 6) : c.writable (c.slot (8*k.val)) := .inr (.inr ⟨k,rfl⟩)

theorem fieldsApart (e : Entry c p s) {m n : Nat} (hm : m+8 ≤ 80) (hn : n+8 ≤ 80)
    (apart : m+8 ≤ n ∨ n+8 ≤ m) :
    ∀ x < 8, ∀ y < 8, p.physical (c.slot m + BitVec.ofNat 64 x) ≠
      p.physical (c.slot n + BitVec.ofNat 64 y) := by
  intro x hx y hy eq
  have same := e.isolatedFrame _ _ (slotSpan e.frameValid _ hm x hx) eq
  unfold Call.slot at same
  rw [VarintLength.RISCV64.address_offset, VarintLength.RISCV64.address_offset, BitVec.add_right_inj] at same
  have nat := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show m+x < 2^64 by omega),
    Nat.mod_eq_of_lt (show n+y < 2^64 by omega)] at nat
  omega

theorem savedAway (e : Entry c p s) {address a : Address} (word : Address)
    (can : c.writable address)
    (away : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) ≠ a) :
    (patchWord t (p.physical address) word).mem[a.toNat]? = t.mem[a.toNat]? := by
  apply ShellPollSet.RISCV64.patchWord_outside
  intro i hi
  rw [← e.contiguous _ can i hi]
  exact Ne.symm (away i hi)

theorem countSpan (e : Entry c p s) : Span (⟨c.queue 16,8⟩ : Region) (c.queue 16) 8 := by
  have fit := e.stateFits
  unfold partOffset at fit
  have valid : (⟨c.queue 16,8⟩ : Region).Valid := by
    change (c.events + BitVec.ofNat 64 16).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    change (c.events.toNat + 16) % 2^64 + 8 ≤ 2^64
    omega
  exact fun _ hi => region_contains_offset _ valid _ hi

theorem countSaved (e : Entry c p s) (h : SavedLink c p s t) :
    Saved c p s (storeAdvanced p c.base 14 t (c.queue 16) (amount c)) [] := by
  have span := stateSpan e.stateValid 16 (n := 8) (by decide)
  have link := slotSpan e.frameValid 72 (n := 8) (by decide)
  have can : c.writable (c.slot 72) := .inr (.inl rfl)
  have write : c.writable (c.queue 16) := .inl rfl
  have mem := stored_mem (p := p) (base := c.base) (i := 14) (s := t) (c.queue 16) (amount c)
  refine ⟨?_,by simp,?_,?_,?_⟩
  · rw [sameView p mem, e.unchanged write _ (fun x hx y hy => e.frameState _ (link x hx) _ (span y hy)),
      sameView p h]
    exact MplexHeader.RISCV64.mapped_saved_word p s _ c.returnPC (e.contiguous _ can)
  · rw [sameView p mem]
    exact MplexHeader.RISCV64.mapped_saved_word p t _ (amount c) (e.contiguous _ write)
  · intro a af ac
    rw [sameView p mem]
    have away (i : Nat) (hi : i < 8) :
        p.physical (c.queue 16 + BitVec.ofNat 64 i) ≠ p.physical a :=
      fun eq => ac ((e.isolatedState _ _ (span i hi) eq) ▸ countSpan e i hi)
    have clear (i : Nat) (hi : i < 8) :
        p.physical (c.slot 72 + BitVec.ofNat 64 i) ≠ p.physical a :=
      fun eq => af ((e.isolatedFrame _ _ (link i hi) eq) ▸ link i hi)
    change ((patchWord t _ _).mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
    rw [savedAway e _ write away, show t.mem = _ from h, savedAway e _ can clear]
  · intro a af aq
    rw [mem, savedAway e _ write (fun i hi => aq _ (span i hi)), show t.mem = _ from h,
      savedAway e _ can (fun i hi => af _ (link i hi))]

theorem Saved.store (e : Entry c p s) (h : Saved c p s t ks) (i : Fin 33) (k : Fin 6) :
    Saved c p s (storeAdvanced p c.base i t (c.slot (8*k.val)) (field c k)) (k :: ks) := by
  have can := slotWritable c k
  have fits : 8*k.val+8 ≤ 80 := by omega
  have span := slotSpan e.frameValid _ fits
  have mem := stored_mem (p := p) (base := c.base) (i := i) (s := t) (c.slot (8*k.val)) (field c k)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [sameView p mem, e.unchanged can _ (fieldsApart e (by decide : 72+8 ≤ 80) fits (by omega)), h.link]
  · intro l member
    rw [sameView p mem]
    by_cases eq : l = k
    · subst l
      exact MplexHeader.RISCV64.mapped_saved_word p t _ (field c k) (e.contiguous _ can)
    · have diff : l.val ≠ k.val := fun equal => eq (Fin.ext equal)
      rw [e.unchanged can _ (fieldsApart e (by omega : 8*l.val+8 ≤ 80) fits (by omega))]
      exact h.words l ((List.mem_cons.mp member).resolve_left eq)
  · rw [sameView p mem, e.unchanged can _ (fun x hx y hy => Ne.symm
      (e.frameState _ (span y hy) _ (stateSpan e.stateValid 16 (n := 8) (by decide) x hx))), h.count]
  · intro a af ac
    rw [← h.rest a af ac, sameView p mem]
    have clear (j : Nat) (hj : j < 8) :
        p.physical (c.slot (8*k.val) + BitVec.ofNat 64 j) ≠ p.physical a :=
      fun eq => af ((e.isolatedFrame _ _ (span j hj) eq) ▸ span j hj)
    change ((patchWord t _ _).mem[(p.physical a).toNat]?).getD 0 = (t.mem[(p.physical a).toNat]?).getD 0
    rw [savedAway e _ can clear]
  · intro a af aq
    rw [mem, savedAway e _ can (fun j hj => af _ (span j hj)), h.outside a af aq]

end Libp2p.QEvDrop.RISCV64
