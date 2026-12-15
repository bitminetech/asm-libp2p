import Proofs.IdxAddARM64Frame
import Proofs.ShellAddressARM64Steps
import Proofs.AllocSlotARM64Frame
import Proofs.AllocSlotReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.AllocSlot.ARM64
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
    (w : Writable q (s.readReg64 .x1) (s.readReg64 .x2) p) (v : Word) :
    Ready base s q (m.write64 p v) := by
  apply r.update b
  · intro a outside
    apply write64_outside
    rintro j rfl
    exact outside (covers w j.isLt)
  · intro a k
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]
  · intro a
    simp only [Memory.write64, write8_perm]

end Libp2p.AllocSlot.ARM64
