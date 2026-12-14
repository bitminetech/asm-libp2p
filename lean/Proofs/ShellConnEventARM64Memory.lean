import Proofs.ShellAddressARM64Steps
import Proofs.ShellConnEventARM64Frame
import Proofs.ShellConnEventReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ShellConnEvent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

theorem target_inside {q : Request} {s p : Word} (valid : Valid q) (ok : Fits q)
    (target : Target s q p) (j : Fin 8) :
    Contains s q.extent (p + BitVec.ofNat 64 j.val) := by
  obtain ⟨off,h,rfl⟩ := bounded valid ok target
  exact ⟨⟨off + j.val, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

structure Ready (base : Word) (s : State) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a, m.canWrite a 8 = s.mem.canWrite a 8

theorem Ready.store {base : Word} {s : State} {q : Request} {m : Memory} {p : Word}
    (ready : Ready base s m) (entry : CallBoundary base s q) (ok : Fits q)
    (target : Target (s.readReg64 .x0) q p) (v : Word) : Ready base s (m.write64 p v) := by
  constructor
  · apply image_transport ready.code
    intro j
    apply write64_outside
    intro k eq
    exact (entry.separate _ (target_inside entry.valid ok target k)).1 ⟨j,eq.symm⟩
  · intro a
    rw [← ready.grants]
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]

theorem flags_adv (s : State) (f : PState) : (s.setPState f).advancePC.pstate = f := rfl

end Libp2p.ShellConnEvent.ARM64
