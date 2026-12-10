import Proofs.VarintPutRISCV64RAM
import Models.RISCV64Placement

namespace Libp2p.VarintPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

/-- Registers touched by this leaf, including the architectural next PC. -/
def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x12 | .x13 | .x14 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨fun r unchanged => (tu.registers r unchanged).trans (st.registers r unchanged),
    tu.tags.trans st.tags, tu.effects.trans st.effects, tu.cycles.trans st.cycles,
    tu.choices.trans st.choices⟩

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨Kept.refl s, RAMFrame.refl _ _⟩

theorem Stable.put {p : Placement} {s t : Machine} (stable : Stable p s t)
    (r : Register) (value : RegisterType r) (permitted : volatile r = true) :
    Stable p s (put t r value) := by
  refine ⟨stable.1.trans ⟨?_, rfl, rfl, rfl, rfl⟩, stable.2⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [permitted] at unchanged

theorem Stable.patch {p : Placement} {s t : Machine} (stable : Stable p s t)
    (a : Address) (v : BitVec 8) (ordinary : p.ordinary (p.physical a)) :
    Stable p s (patchByte t (p.physical a) v) := by
  exact ⟨stable.1.trans ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩,
    stable.2.trans (p.frame_insert t a v ordinary)⟩

/-- Only physical backing of the output may change. -/
def OutputBacking (p : Placement) (output : Region) (physical : Address) : Prop :=
  ∃ a, output.Contains a ∧ p.physical a = physical

structure Frame (p : Placement) (output : Region) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ physical, ¬OutputBacking p output physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?

theorem Frame.refl (p : Placement) (output : Region) (s : Machine) : Frame p output s s :=
  ⟨Stable.refl p s, fun _ _ => rfl⟩

theorem Frame.put {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (r : Register) (value : RegisterType r)
    (permitted : volatile r = true) : Frame p output s (put t r value) :=
  ⟨frame.stable.put r value permitted, frame.outside⟩

theorem Frame.patch {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (a : Address) (v : BitVec 8)
    (inside : output.Contains a) (ordinary : p.ordinary (p.physical a)) :
    Frame p output s (patchByte t (p.physical a) v) := by
  refine ⟨frame.stable.patch a v ordinary, ?_⟩
  intro physical outside
  have apart : (p.physical a).toNat ≠ physical.toNat := by
    intro eq
    apply outside
    exact ⟨a, inside, BitVec.eq_of_toNat_eq eq⟩
  simpa [patchByte, Std.ExtHashMap.getElem?_insert, apart] using frame.outside physical outside

theorem Frame.view_outside {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (a : Address)
    (apart : ∀ b, output.Contains b → p.physical b ≠ p.physical a) :
    (p.view t).byteAt a = (p.view s).byteAt a := by
  have outside : ¬OutputBacking p output (p.physical a) := by
    rintro ⟨b, inside, eq⟩
    exact apart b inside eq
  change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [frame.outside _ outside]


/-- Aligned word stores preserve the output frame when the platform maps their
    eight bytes to contiguous ordinary physical RAM. -/
theorem Frame.patchWord {p : Placement} {output : Region} {s t : Machine}
    (frame : Frame p output s t) (address : Address) (word : BitVec 64)
    (inside : ∀ i < 8, output.Contains (address + BitVec.ofNat 64 i))
    (contiguous : ∀ i < 8, p.physical (address + BitVec.ofNat 64 i) = p.physical address + BitVec.ofNat 64 i)
    (ordinary : ∀ i < 8, p.ordinary (p.physical (address + BitVec.ofNat 64 i))) :
    Frame p output s (patchWord t (p.physical address) word) := by
  have loop (indices : List Nat) (valid : ∀ i ∈ indices, i < 8) {u : Machine}
      (framed : Frame p output s u) :
      Frame p output s (indices.foldl (fun m i => patchByte m (p.physical address + BitVec.ofNat 64 i)
        ((word >>> (8 * i)).setWidth 8)) u) := by
    induction indices generalizing u with
    | nil => exact framed
    | cons index tail ih =>
      simp only [List.foldl_cons]
      have bound : index < 8 := valid index (by simp)
      apply ih (fun j member => valid j (by simp [member]))
      rw [← contiguous index bound]
      exact framed.patch _ _ (inside index bound) (ordinary index bound)
  exact loop (List.range 8) (by simp) frame

end Libp2p.VarintPut.RISCV64
