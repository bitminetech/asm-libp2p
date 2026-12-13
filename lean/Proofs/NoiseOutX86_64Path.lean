import Proofs.NoiseOutX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.NoiseOut.X86_64

open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN)

theorem writeLeavesImage {base p v : Val} {m : Mem} (loaded : ImageLoaded base m)
    (apart : ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ImageLoaded base (m.writeSize .q p v) := by
  unfold ImageLoaded at *
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  exact apart i (List.mem_range.mp member)

theorem writeLeavesWord {p q v : Val} {m : Mem}
    (apart : ∀ i < 8, ∀ j < 8, q + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    (m.writeSize .q p v).readSize .q q = m.readSize .q q := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  exact apart i inside

theorem connField (s : Cpu) (off : Nat) (j : Nat) (within : off + j < connectionExtent) :
    InBytes (s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 j) s.regs.rdi connectionExtent := by
  exact ⟨⟨off + j, within⟩, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem connField_code {base : Val} {s : Cpu} (entry : Entry base s)
    (off : Nat) (inside : off + 8 ≤ connectionExtent) :
    ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
  intro i hi j hj hit
  have own := (entry.connOwned ⟨off + j, by omega⟩).1
  exact own ⟨⟨i, hi⟩, by simpa [BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩

theorem connField_stack {base : Val} {s : Cpu} (entry : Entry base s)
    (off : Nat) (inside : off + 8 ≤ connectionExtent) :
    ∀ i < 8, ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdi + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
  intro i hi j hj hit
  have own := (entry.connOwned ⟨off + j, by omega⟩).2.2.2
  exact own ⟨⟨i, hi⟩, by simpa [BitVec.ofNat_add, BitVec.add_assoc] using hit.symm⟩

theorem output_code {base : Val} {s : Cpu} (entry : Entry base s) :
    ∀ i < image.length, ∀ j < 8, base + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j := by
  intro i hi j hj hit
  exact (entry.outputOwned ⟨j, hj⟩).1 ⟨⟨i, hi⟩, hit.symm⟩

theorem output_stack {base : Val} {s : Cpu} (entry : Entry base s) :
    ∀ i < 8, ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j := by
  intro i hi j hj hit
  exact (entry.outputOwned ⟨j, hj⟩).2.2 ⟨⟨i, hi⟩, hit.symm⟩

inductive Route (base : Val) (initial : Cpu) : Cpu → List Nat → Cpu → Prop
  | done (s : Cpu) : Route base initial s [] s
  | visit {s final : Cpu} {i : Nat} {tail : List Nat} (bound : i < 16)
      (running : s.ms = none) (image : ImageLoaded base s.mem)
      (pc : s.rip = base + BitVec.ofNat 64 offsets[i])
      (capBranch : i = 5 → canonical (s.rip + 2 + 33) = true)
      (transportBranch : i = 9 → canonical (s.rip + 2 + 7) = true)
      (returning : i = 13 ∨ i = 15 → canonical (s.mem.readSize .q s.regs.rsp) = true)
      (observation : observation s instructions[i] = eventAt base initial i)
      (rest : Route base initial (effect i s) tail final) :
      Route base initial s (i :: tail) final

theorem Route.trace {base : Val} {initial s final : Cpu} {sites : List Nat}
    (route : Route base initial s sites final) :
    Retires base (sites.map (eventAt base initial)) s final := by
  induction route with
  | done s => exact .done s
  | @visit s final i tail bound running image pc capBranch transportBranch returning observation rest ih =>
    have decoded : fetch base s = some instructions[i]! := fetch_site base s i bound image pc
    rw [getElem!_pos instructions i (show i < instructions.length from bound)] at decoded
    have actual := instruction_effect ⟨i, bound⟩ s running capBranch transportBranch returning
    exact .next (observation ▸ actual ▸ ObservedStep.exec ⟨i, bound⟩ running decoded) ih

end Libp2p.NoiseOut.X86_64
