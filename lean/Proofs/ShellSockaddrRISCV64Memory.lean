import Proofs.ShellSockaddrRISCV64RAM
import Proofs.ShellRoomRISCV64Locality

namespace Libp2p.ShellSockaddr.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte patchByte_commute applyPeerWrites view_patch_peer put_patch_commute address_offset)
open Libp2p.ShellRoom.RISCV64 (Stable)

theorem patchWidth_commute_peer (s : Machine) (n : Nat) (physical peer : Address) (value : BitVec (8 * n)) (byte : BitVec 8)
    (apart : ∀ i < n, peer ≠ physical + BitVec.ofNat 64 i) :
    patchWidth n (patchByte s peer byte) physical value = patchByte (patchWidth n s physical value) peer byte := by
  have fold (indices : List Nat) (bound : ∀ i ∈ indices, i < n) (state : Machine) :
      indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) (patchByte state peer byte) =
      patchByte (indices.foldl (fun m i => patchByte m (physical + BitVec.ofNat 64 i)
        ((value >>> (8 * i)).setWidth 8)) state) peer byte := by
    induction indices generalizing state with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [patchByte_commute state peer (physical + BitVec.ofNat 64 i) byte _
        (apart i (bound i (by simp)))]
      exact ih (by intro j hj; exact bound j (by simp [hj])) _
  exact fold (List.range n) (by intro i hi; simpa using hi) s

theorem patchWidth_commute_peers (s : Machine) (n : Nat) (physical : Address) (value : BitVec (8 * n))
    (writes : List (Address × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i < n, w.1 ≠ physical + BitVec.ofNat 64 i) :
    patchWidth n (applyPeerWrites s writes) physical value =
      applyPeerWrites (patchWidth n s physical value) writes := by
  induction writes generalizing s with
  | nil => simp only [applyPeerWrites, List.foldl_nil]
  | cons w rest ih =>
    have head := apart w (by simp)
    have tail : ∀ v ∈ rest, ∀ i < n, v.1 ≠ physical + BitVec.ofNat 64 i := by
      intro v mem; exact apart v (by simp [mem])
    change patchWidth n (applyPeerWrites (patchByte s w.1 w.2) rest) physical value =
      applyPeerWrites (patchByte (patchWidth n s physical value) w.1 w.2) rest
    rw [ih _ tail, patchWidth_commute_peer s n physical w.1 value w.2 head]

theorem patch_regs (s : Machine) (n : Nat) (a : Address) (v : BitVec (8 * n)) :
    (patchWidth n s a v).regs = s.regs := by
  unfold patchWidth
  induction List.range n generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (patchByte s _ _)

theorem put_patch (s : Machine) (n : Nat) (a : Address) (v : BitVec (8 * n))
    (r : Register) (word : RegisterType r) :
    put (patchWidth n s a v) r word = patchWidth n (put s r word) a v := by
  unfold patchWidth
  induction List.range n generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    exact congrArg (fun m => rest.foldl (fun m i => patchByte m (a + BitVec.ofNat 64 i) ((v >>> (8 * i)).setWidth 8)) m)
      (put_patch_commute s _ _ r word)

theorem patch_mem (s t : Machine) (n : Nat) (a : Address) (v : BitVec (8 * n)) (same : s.mem = t.mem) :
    (patchWidth n s a v).mem = (patchWidth n t a v).mem := by
  unfold patchWidth
  induction List.range n generalizing s t with
  | nil => exact same
  | cons i rest ih =>
    apply ih
    simp only [patchByte, same]

theorem patch_outside (s : Machine) (n : Nat) (a other : Address) (v : BitVec (8 * n))
    (apart : ∀ i < n, other ≠ a + BitVec.ofNat 64 i) :
    (patchWidth n s a v).mem[other.toNat]? = s.mem[other.toNat]? := by
  unfold patchWidth
  have fold (indices : List Nat) (inside : ∀ i ∈ indices, i < n) (t : Machine) :
      (indices.foldl (fun m i => patchByte m (a + BitVec.ofNat 64 i) ((v >>> (8 * i)).setWidth 8)) t).mem[other.toNat]? =
        t.mem[other.toNat]? := by
    induction indices generalizing t with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldl_cons]
      rw [ih (fun j member => inside j (by simp [member]))]
      have away := fun h => apart i (inside i (by simp)) (BitVec.eq_of_toNat_eq h)
      simp only [patchByte, Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm away, if_false]
  exact fold (List.range n) (fun i member => List.mem_range.mp member) s

theorem stable_patch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (n : Nat) (a : Address) (v : BitVec (8 * n)) (allowed : ∀ i < n, p.ordinary (a + BitVec.ofNat 64 i)) :
    Stable p s (patchWidth n t a v) := by
  unfold patchWidth
  have fold (indices : List Nat) (inside : ∀ i ∈ indices, i < n) (u : Machine) (kept : Stable p s u) :
      Stable p s (indices.foldl (fun m i => patchByte m (a + BitVec.ofNat 64 i) ((v >>> (8 * i)).setWidth 8)) u) := by
    induction indices generalizing u with
    | nil => exact kept
    | cons i tail ih =>
      apply ih (fun j member => inside j (by simp [member]))
      exact ⟨⟨kept.1.registers, kept.1.tags, kept.1.effects, kept.1.cycles, kept.1.choices⟩, kept.2.trans (RAMFrame.insert (allowed i (inside i (by simp))) _)⟩
  exact fold (List.range n) (fun i member => List.mem_range.mp member) t stable

def MemoryFrame (p : Placement) (output length : Address) (s t : Machine) : Prop :=
  ∀ a, ¬ Output p output length a → t.mem[a.toNat]? = s.mem[a.toNat]?

theorem frame_patch {p : Placement} {s t : Machine} {output length : Address} (h : MemoryFrame p output length s t)
    (n : Nat) (a : Address) (v : BitVec (8 * n)) (owned : ∀ i < n, Output p output length (a + BitVec.ofNat 64 i)) :
    MemoryFrame p output length s (patchWidth n t a v) := by
  intro other outside
  rw [patch_outside t n a other v (fun i hi eq => outside (eq ▸ owned i hi))]
  exact h other outside

theorem mapped_congr (p : Placement) (s t : Machine) (a : Address) (n : Nat)
    (same : ∀ i < n, (p.view s).byteAt (a + BitVec.ofNat 64 i) = (p.view t).byteAt (a + BitVec.ofNat 64 i)) :
    mappedBytes (p.view s) a n = mappedBytes (p.view t) a n := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => simpa [mappedBytes] using same 0 (by decide)
      | succ n =>
        simp only [mappedBytes]
        rw [show (p.view s).byteAt a = (p.view t).byteAt a by simpa using same 0 (by omega)]
        rw [ih (n + 1) (by omega) (a + 1#64) (by
          intro i hi
          simpa [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1#64)] using same (i + 1) (by omega))]

end Libp2p.ShellSockaddr.RISCV64
