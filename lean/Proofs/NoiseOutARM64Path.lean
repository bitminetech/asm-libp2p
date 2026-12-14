import Proofs.NoiseOutARM64Steps

namespace Libp2p.NoiseOut.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (write64_outside write8_allPerm read64_write64_disjoint)

theorem write_loaded {base ptr : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : HasImage base m)
    (disjoint : ∀ (i : Fin 17) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ ptr + BitVec.ofNat 64 k.val) :
    HasImage base (m.write64 ptr v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := write64_outside m ptr
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = _ at h0
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = _ at h1
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = _ at h2
  change (m.write64 ptr v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = _ at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨aligned,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word⟩

theorem write64_perms (m : Memory) (p q : Word) (v : Word) (f : Option Perm → Bool) (n : Nat) :
    (m.write64 p v).allPerm f q n = m.allPerm f q n := by
  simp [Memory.write64, write8_allPerm]

theorem write64_readable (m : Memory) (p q : Word) (v : Word)
    (apart : ∀ i j : Fin 8, q + BitVec.ofNat 64 i.val ≠ p + BitVec.ofNat 64 j.val) :
    (m.write64 p v).canRead q 8 = m.canRead q 8 := by
  have cell (i : Fin 8) := write64_outside m p (q + BitVec.ofNat 64 i.val) v (apart i)
  have h0 := cell 0; have h1 := cell 1; have h2 := cell 2; have h3 := cell 3
  have h4 := cell 4; have h5 := cell 5; have h6 := cell 6; have h7 := cell 7
  change (m.write64 p v).cells (q + 0#64) = m.cells (q + 0#64) at h0
  change (m.write64 p v).cells (q + 1#64) = m.cells (q + 1#64) at h1
  change (m.write64 p v).cells (q + 2#64) = m.cells (q + 2#64) at h2
  change (m.write64 p v).cells (q + 3#64) = m.cells (q + 3#64) at h3
  change (m.write64 p v).cells (q + 4#64) = m.cells (q + 4#64) at h4
  change (m.write64 p v).cells (q + 5#64) = m.cells (q + 5#64) at h5
  change (m.write64 p v).cells (q + 6#64) = m.cells (q + 6#64) at h6
  change (m.write64 p v).cells (q + 7#64) = m.cells (q + 7#64) at h7
  simp only [BitVec.add_zero] at h0
  simp [Memory.canRead, write64_perms, Memory.allNoLazyFree, Memory.isLazyFree,
    BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]

theorem writes_in_code_apart {base ptr : Word} (disjoint : separate base 68 ptr 8)
    (i : Fin 17) (j : Fin 4) (k : Fin 8) :
    base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ ptr + BitVec.ofNat 64 k.val := by
  intro eq
  apply disjoint _ _ ⟨k, eq⟩
  refine ⟨⟨4*i.val+j.val, by omega⟩, ?_⟩
  simp [BitVec.ofNat_add, BitVec.add_assoc]

theorem code_conn_field {base conn : Word} (disjoint : separate base 68 conn connectionExtent)
    (off : Nat) (within : off + 8 ≤ connectionExtent) :
    separate base 68 (conn + BitVec.ofNat 64 off) 8 := by
  intro a code field
  obtain ⟨i, eq⟩ := field
  apply disjoint _ code
  exact ⟨⟨off + i.val, by omega⟩, by simpa [BitVec.ofNat_add, BitVec.add_assoc] using eq⟩

theorem flagsApart (p : Word) (i j : Fin 8) :
    p + 8 + BitVec.ofNat 64 i.val ≠ p + 152 + BitVec.ofNat 64 j.val := by
  intro eq
  have shifted := congrArg (fun a => a - p) eq
  dsimp only at shifted
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm p, BitVec.add_comm p,
    BitVec.add_sub_cancel, BitVec.add_sub_cancel] at shifted
  have nums := congrArg BitVec.toNat shifted
  have bi : i.val < 8 := i.isLt
  have bj : j.val < 8 := j.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at nums
  change (8 + (i.val % 2^64)) % 2^64 = (152 + (j.val % 2^64)) % 2^64 at nums
  omega

inductive Route (base : Word) (initial : State) : State → List Nat → State → Prop
  | endRoute (s) : Route base initial s [] s
  | visit {s final : State} {i : Nat} {tail : List Nat} (bound : i < 17)
      (image : HasImage base s.mem) (running : s.status = .Running)
      (pc : s.pc = base + BitVec.ofNat 64 (4 * i))
      (access : grant s instructions[i]!) (event : observe s instructions[i]! = eventAt base initial i)
      (rest : Route base initial (stepEffect s i) tail final) :
      Route base initial s (i :: tail) final

theorem Route.trace {base : Word} {initial s final : State} {sites : List Nat}
    (route : Route base initial s sites final) :
    Retires (program base) (sites.map (eventAt base initial)) s final := by
  induction route with
  | endRoute s => exact .done s
  | @visit s final i tail bound image running pc access event route ih =>
    have bound' : i < instructions.length := bound
    simp only [getElem!_pos instructions i bound'] at access event
    have actual := instruction_effect base ⟨i, bound⟩ s access
    have fetched : (program base).fetchMem s.mem s.pc = some instructions[i] := by
      rw [pc]
      exact fetch_instruction image ⟨i, bound⟩
    have member : instructions[i] ∈ instructions := List.getElem_mem _
    exact .next (event ▸ actual ▸ ObservedStep.exec running fetched member access) ih

end Libp2p.NoiseOut.ARM64
