import Proofs.IdxAddARM64Frame
import Proofs.ShellAddressARM64Steps
import Proofs.PromiseAddARM64Frame
import Proofs.PromiseAddReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.PromiseAdd.ARM64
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

theorem Ready.field {base : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready base s q m) (b : CallBoundary base s q)
    (d : Nat) (align : d % 8 = 0) (h : d < 64) :
    let p := s.readReg64 .x0 + BitVec.ofNat 64 d
    m.read64 p = q.word d ∧ m.canRead p 8 = true := by
  let p := s.readReg64 .x0 + BitVec.ofNat 64 d
  have same (j : Nat) (hj : j < 8) :
      m.cells (p + BitVec.ofNat 64 j) = s.mem.cells (p + BitVec.ofNat 64 j) :=
    r.outside _ (fun owned => (b.separate _ owned).2.1
      ⟨⟨d+j,by omega⟩,by simp [p,BitVec.ofNat_add,BitVec.add_assoc]⟩)
  have s0 := same 0 (by decide)
  have s1 := same 1 (by decide)
  have s2 := same 2 (by decide)
  have s3 := same 3 (by decide)
  have s4 := same 4 (by decide)
  have s5 := same 5 (by decide)
  have s6 := same 6 (by decide)
  have s7 := same 7 (by decide)
  have v : s.mem.read64 p = q.word d := b.fields d align h
  have g : s.mem.canRead p 8 = true := b.readInput d align h
  change m.read64 p = _ ∧ m.canRead p 8 = _
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s0 s1 s2 s3 s4 s5 s6 s7
  simpa [Memory.read64, Memory.read8, Memory.canRead, Memory.allPerm, Memory.allNoLazyFree,
    Memory.isLazyFree, Memory.perm, Memory.rawPerm, BitVec.add_assoc, s0,s1,s2,s3,s4,s5,s6,s7] using And.intro v g

end Libp2p.PromiseAdd.ARM64
