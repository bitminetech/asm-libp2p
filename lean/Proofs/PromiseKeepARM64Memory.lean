import Proofs.IdxAddARM64Frame
import Proofs.ShellAddressARM64Steps
import Proofs.PromiseKeepARM64Frame
import Proofs.PromiseKeepReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.PromiseKeep.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

structure Ready (base : Word) (s : State) (q : Request) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a n, m.canWrite a n = s.mem.canWrite a n
  outside : ∀ a, ¬owned s q a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

open Libp2p.VarintLength.ARM64 (write8_perm)
theorem Ready.update {base : Word} {s : State} {q : Request} {m n : Memory}
    (r : Ready base s q m) (b : CallBoundary base s q)
    (unchanged : ∀ a, ¬owned s q a → n.cells a = m.cells a)
    (grant : ∀ a k, n.canWrite a k = m.canWrite a k)
    (perm : ∀ a, n.perm a = m.perm a) : Ready base s q n := by
  refine ⟨image_transport r.code ?_, fun a k => (grant a k).trans (r.grants a k),
    fun a h => (unchanged a h).trans (r.outside a h), fun a => (perm a).trans (r.perms a)⟩
  intro j
  exact unchanged _ (fun inside => (b.separate _ inside).1 ⟨j,rfl⟩)

theorem Ready.store {base : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready base s q m) (b : CallBoundary base s q) {p : Word}
    (inside : InTable (s.readReg64 .x1) p) (d : Nat) (hd : d ≤ 48) (v : Word) :
    Ready base s q (m.write64 (p + BitVec.ofNat 64 d) v) := by
  apply r.update b
  · intro a outside
    apply write64_outside
    intro j hit
    obtain ⟨n,h,e⟩ := fits inside hd j.isLt
    exact outside ⟨⟨n,h⟩,hit.trans e⟩
  · intro a k
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]
  · intro a
    simp only [Memory.write64, write8_perm]

def Unseen (s : State) (m : Memory) (idx : Nat) : Prop :=
  ∀ a, Ahead (s.readReg64 .x1) idx a → m.cells a = s.mem.cells a

theorem Ready.mark {b : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready b s q m) (entry : CallBoundary b s q) {p : Word}
    (inside : InTable (s.readReg64 .x1) p) :
    Ready b s q (m.write64 p free) := by
  simpa using r.store entry inside 0 (by decide) free

theorem Unseen.mark {s : State} {m : Memory} {idx : Nat} {p : Word}
    (u : Unseen s m idx) (atRow : p = record (s.readReg64 .x1) idx) :
    Unseen s (m.write64 p free) (idx+1) := by
  intro a h
  refine Eq.trans ?_ (u a h.weaken)
  apply write64_outside
  exact fun j => h.apart atRow j.isLt

private theorem sameWord {m n : Memory} {p : Word}
    (same : ∀ j < 8, m.cells (p + BitVec.ofNat 64 j) = n.cells (p + BitVec.ofNat 64 j))
    (grant : n.canRead p 8 = true) :
    m.read64 p = n.read64 p ∧ m.canRead p 8 = true := by
  have s0 := same 0 (by decide)
  have s1 := same 1 (by decide)
  have s2 := same 2 (by decide)
  have s3 := same 3 (by decide)
  have s4 := same 4 (by decide)
  have s5 := same 5 (by decide)
  have s6 := same 6 (by decide)
  have s7 := same 7 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s0 s1 s2 s3 s4 s5 s6 s7
  simpa [Memory.read64, Memory.read8, Memory.canRead, Memory.allPerm, Memory.allNoLazyFree,
    Memory.isLazyFree, Memory.perm, Memory.rawPerm, BitVec.add_assoc, s0,s1,s2,s3,s4,s5,s6,s7] using And.intro (rfl : n.read64 p = n.read64 p) grant

private theorem sameByte {m n : Memory} {p : Word} (same : m.cells p = n.cells p)
    (grant : n.canRead p 1 = true) : m.read8 p = n.read8 p ∧ m.canRead p 1 = true := by
  simpa [Memory.read8, Memory.canRead, Memory.allPerm, Memory.allNoLazyFree,
    Memory.isLazyFree, Memory.perm, Memory.rawPerm, same] using And.intro (rfl : n.read8 p = n.read8 p) grant

theorem Unseen.readRow {b : Word} {s : State} {q : Request} {m : Memory} {idx : Nat} {p : Word}
    (u : Unseen s m idx) (entry : CallBoundary b s q) (atRow : p = record (s.readReg64 .x1) idx)
    (lt : idx < capacity) :
    m.read64 p = s.mem.read64 p ∧ m.canRead p 8 = true := by
  refine sameWord ?_ (entry.readRow p ⟨idx,lt,atRow⟩)
  intro j hj
  exact u _ ⟨idx,Nat.le_refl _,lt,0+j,by omega,by simp [atRow,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem Unseen.readLength {b : Word} {s : State} {q : Request} {m : Memory} {idx : Nat} {p : Word}
    (u : Unseen s m idx) (entry : CallBoundary b s q) (atRow : p = record (s.readReg64 .x1) idx)
    (lt : idx < capacity) :
    m.read64 (p+16) = s.mem.read64 (p+16) ∧ m.canRead (p+16) 8 = true := by
  refine sameWord ?_ (entry.readLength p ⟨idx,lt,atRow⟩)
  intro j hj
  exact u _ ⟨idx,Nat.le_refl _,lt,16+j,by omega,by simp [atRow,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem Ready.readByte {b : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready b s q m) (entry : CallBoundary b s q) (i : Nat) (hi : i < q.count) :
    m.read8 ((s.readReg64 .x0) + BitVec.ofNat 64 i + 8) = s.mem.read8 ((s.readReg64 .x0) + BitVec.ofNat 64 i + 8) ∧ m.canRead ((s.readReg64 .x0) + BitVec.ofNat 64 i + 8) 1 = true := by
  have upper := entry.valid.2.1
  refine sameByte ?_ (entry.readByte i hi)
  exact r.outside _ (fun h => (entry.separate _ h).2.1
    ⟨⟨i+8,by omega⟩,by simp [BitVec.ofNat_add,BitVec.add_assoc]⟩)

theorem Unseen.readID {b : Word} {s : State} {q : Request} {m : Memory} {idx : Nat} {p : Word}
    (u : Unseen s m idx) (entry : CallBoundary b s q) (atRow : p = record (s.readReg64 .x1) idx)
    (lt : idx < capacity) (i : Nat) (hi : i < q.count) :
    m.read8 (p + BitVec.ofNat 64 i + 24) = s.mem.read8 (p + BitVec.ofNat 64 i + 24) ∧ m.canRead (p + BitVec.ofNat 64 i + 24) 1 = true := by
  have upper := entry.valid.2.1
  refine sameByte ?_ (entry.readID p ⟨idx,lt,atRow⟩ i hi)
  exact u _ ⟨idx,Nat.le_refl _,lt,i+24,by omega,by simp [atRow,BitVec.ofNat_add,BitVec.add_assoc]⟩

end Libp2p.PromiseKeep.ARM64
