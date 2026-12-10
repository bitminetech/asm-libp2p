import Requirements.ShellPollSetARM64
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ShellPollSet.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (write8_perm)

theorem outside_write8 (m : Memory) (p a : BitVec 64) (v : BitVec 8) (apart : a ≠ p) :
    (m.write8 p v).cells a = m.cells a := by
  simp [Memory.write8, apart]

theorem outside_write16 (m : Memory) (p a : BitVec 64) (v : BitVec 16)
    (apart : ¬ InBytes a p 2) : (m.write16 p v).cells a = m.cells a := by
  have h0 : a ≠ p := fun eq => apart ⟨0, by simpa using eq⟩
  have h1 : a ≠ p + 1#64 := fun eq => apart ⟨1, eq⟩
  simp only [Memory.write16, BitVec.add_zero]
  rw [outside_write8 _ _ _ _ h1, outside_write8 _ _ _ _ h0]

theorem outside_write32 (m : Memory) (p a : BitVec 64) (v : BitVec 32)
    (apart : ¬ InBytes a p 4) : (m.write32 p v).cells a = m.cells a := by
  have h0 : a ≠ p := fun eq => apart ⟨0, by simpa using eq⟩
  have h1 : a ≠ p + 1#64 := fun eq => apart ⟨1, eq⟩
  have h2 : a ≠ p + 2#64 := fun eq => apart ⟨2, eq⟩
  have h3 : a ≠ p + 3#64 := fun eq => apart ⟨3, eq⟩
  simp only [Memory.write32, BitVec.add_zero]
  rw [outside_write8 _ _ _ _ h3, outside_write8 _ _ _ _ h2,
    outside_write8 _ _ _ _ h1, outside_write8 _ _ _ _ h0]

theorem outside_socket (layout : Layout) (m : Memory) (p a v : BitVec 64)
    (apart : ¬ InBytes a p (socketWidth layout)) :
    (writeSocket layout m p v).cells a = m.cells a := by
  cases layout
  · exact outside_write32 _ _ _ _ apart
  · exact Libp2p.VarintLength.ARM64.write64_outside _ _ _ _ (fun i eq => apart ⟨i, eq⟩)

theorem socket_perm (layout : Layout) (m : Memory) (p a v : BitVec 64) :
    (writeSocket layout m p v).perm a = m.perm a := by
  cases layout <;> simp only [writeSocket, Memory.write32, Memory.write64, write8_perm]

theorem events_perm (m : Memory) (p a : BitVec 64) (v : BitVec 16) :
    (m.write16 p v).perm a = m.perm a := by simp only [Memory.write16, write8_perm]

theorem allPerm_congr {a b : Memory} (h : ∀ p, a.perm p = b.perm p)
    (p : BitVec 64) (n : Nat) (f : Option Perm → Bool) : a.allPerm f p n = b.allPerm f p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, h, ih]

theorem record_contains {layout : Layout} {record a : BitVec 64} :
    InBytes a record (socketWidth layout) ∨ InBytes a (eventsAddress layout record) 2 ∨
      InBytes a (reventsAddress layout record) 2 → InBytes a record layout.stride := by
  rintro (⟨i, eq⟩ | ⟨i, eq⟩ | ⟨i, eq⟩)
  · exact ⟨⟨i.val, by cases layout <;> exact Nat.lt_trans i.isLt (by decide)⟩, eq⟩
  · refine ⟨⟨socketWidth layout + i.val, ?_⟩, ?_⟩
    · have := i.isLt
      cases layout <;>
        simp only [socketWidth, Libp2p.ShellPollEvents.Layout.stride, Libp2p.ShellPollEvents.Layout.shift] <;> omega
    · simpa [eventsAddress, BitVec.ofNat_add, BitVec.add_assoc] using eq
  · refine ⟨⟨layout.reventsOffset + i.val, ?_⟩, ?_⟩
    · have := i.isLt
      cases layout <;>
        simp only [Libp2p.ShellPollEvents.Layout.reventsOffset,
          Libp2p.ShellPollEvents.Layout.stride, Libp2p.ShellPollEvents.Layout.shift] <;> omega
    · simpa [reventsAddress, BitVec.ofNat_add, BitVec.add_assoc] using eq

theorem outside_socketMemory (layout : Layout) (s : State) (a : BitVec 64)
    (outside : ¬ InBytes a (record layout s) layout.stride) :
    (socketMemory layout s).cells a = s.mem.cells a :=
  outside_socket _ _ _ _ _ (fun hit => outside (record_contains (Or.inl hit)))

theorem outside_eventMemory (layout : Layout) (s : State) (a : BitVec 64)
    (outside : ¬ InBytes a (record layout s) layout.stride) :
    (eventMemory layout s).cells a = s.mem.cells a :=
  (outside_write16 _ _ _ _ (fun hit => outside (record_contains (Or.inr (Or.inl hit))))).trans
    (outside_socketMemory _ _ _ outside)

theorem outside_referenceMemory (layout : Layout) (s : State) (a : BitVec 64)
    (outside : ¬ InBytes a (record layout s) layout.stride) :
    (referenceMemory layout s).cells a = s.mem.cells a :=
  (outside_write16 _ _ _ _ (fun hit => outside (record_contains (Or.inr (Or.inr hit))))).trans
    (outside_eventMemory _ _ _ outside)

theorem agrees_loaded {layout : Layout} {base : BitVec 64} {m n : Memory}
    (loaded : HasImage layout base m)
    (agree : ∀ a, InBytes a base 36 → n.cells a = m.cells a) : HasImage layout base n := by
  intro i
  obtain ⟨aligned, allowed, word⟩ := loaded i
  have supported : i.val < 9 := by have h := i.isLt; cases layout <;> exact h
  have cell (j : Fin 4) : n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    apply agree
    exact ⟨⟨4 * i.val + j.val, by omega⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  have h0 : n.cells (base + BitVec.ofNat 64 (4 * i.val)) = m.cells (base + BitVec.ofNat 64 (4 * i.val)) := by
    simpa using cell 0
  have h1 : n.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) := cell 1
  have h2 : n.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) := cell 2
  have h3 : n.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) := cell 3
  simp only [BitVec.add_assoc] at h1 h2 h3
  exact ⟨aligned,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using allowed,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

theorem apart_input {layout : Layout} {base : BitVec 64} {s : State}
    (entry : Entry layout base s) (a : BitVec 64) (r : Reg) (hit : InBytes a (s.readReg64 r) 8)
    (input : r ∈ [Reg.x0, Reg.x1, Reg.x2]) :
    ¬ InBytes a (record layout s) layout.stride := by
  rintro ⟨i, rfl⟩
  have owned := entry.arrayBorrow.owned i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at input
  rcases input with rfl | rfl | rfl
  · exact owned.2.1 hit
  · exact owned.2.2.1 hit
  · exact owned.2.2.2.1 hit

theorem apart_code {layout : Layout} {base : BitVec 64} {s : State}
    (entry : Entry layout base s) (a : BitVec 64) (code : InBytes a base 36) :
    ¬ InBytes a (record layout s) layout.stride := by
  rintro ⟨i, rfl⟩
  exact (entry.arrayBorrow.owned i).1 code

end Libp2p.ShellPollSet.ARM64
