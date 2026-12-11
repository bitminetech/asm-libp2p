import Proofs.ByteComparisonRISCV64Linked

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (UserRAM)
open Libp2p.VarintPut.RISCV64 (OrdinaryWordWrite patchByte patchWord)

def localRegister (r : Register) : Bool :=
  match r with
  | .x1 | .x2 => true
  | _ => ByteEquality.RISCV64.volatile r

structure Stable (p : Placement) (s t : Machine) : Prop where
  registers : ∀ r, localRegister r = false → t.regs.get? r = s.regs.get? r
  ram : RAMFrame p.ordinary s t
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

theorem Stable.refl (p : Placement) (s : Machine) : Stable p s s :=
  ⟨fun _ _ => rfl, RAMFrame.refl _ _, rfl, rfl, rfl, rfl⟩

theorem Stable.trans {p : Placement} {s t u : Machine} (a : Stable p s t) (b : Stable p t u)
    : Stable p s u :=
  ⟨fun r h => (b.registers r h).trans (a.registers r h), a.ram.trans b.ram,
    b.tags.trans a.tags, b.effects.trans a.effects, b.cycles.trans a.cycles,
    b.choices.trans a.choices⟩

theorem Stable.putLocal (p : Placement) (s : Machine) (r : Register) (localReg : localRegister r = true)
    (value : RegisterType r) : Stable p s (put s r value) := by
  refine ⟨?_, RAMFrame.same rfl, rfl, rfl, rfl, rfl⟩
  intro q fixed
  apply read_put_other
  intro eq
  subst q
  rw [localReg] at fixed
  contradiction

theorem Stable.leaf {p : Placement} {s t : Machine}
    (h : ByteEquality.RISCV64.Stable p s t) : Stable p s t := by
  refine ⟨?_, h.2, h.1.tags, h.1.effects, h.1.cycles, h.1.choices⟩
  intro r retained
  apply h.1.registers
  cases r <;> simp_all only [localRegister, ByteEquality.RISCV64.volatile, Bool.true_eq_false]

def Backed (p : Placement) (regions : List Region) (physical : Address) : Prop :=
  ∃ r ∈ regions, ∃ a, r.Contains a ∧ p.physical a = physical

structure Frame (p : Placement) (writes : List Region) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ a, ¬Backed p writes a → t.mem[a.toNat]? = s.mem[a.toNat]?

theorem Frame.trans {p : Placement} {writes : List Region} {s t u : Machine}
    (a : Frame p writes s t) (b : Frame p writes t u) : Frame p writes s u :=
  ⟨a.stable.trans b.stable, fun addr h => (b.outside addr h).trans (a.outside addr h)⟩

theorem Frame.putLocal (p : Placement) (writes : List Region) (s : Machine)
    (r : Register) (localReg : localRegister r = true) (value : RegisterType r) :
    Frame p writes s (put s r value) :=
  ⟨Stable.putLocal p s r localReg value, fun _ _ => rfl⟩

theorem Frame.leaf {p : Placement} {writes : List Region} {out : Region} {s t : Machine}
    (member : out ∈ writes) (h : ByteEquality.RISCV64.Frame p out s t) : Frame p writes s t :=
  ⟨Stable.leaf h.stable, fun addr outside => h.outside addr
    (fun ⟨a, included, address⟩ => outside ⟨out, member, a, included, address⟩)⟩

theorem Frame.patch {p : Placement} {writes : List Region} {s t : Machine}
    (frame : Frame p writes s t) (a : Address) (v : BitVec 8)
    (member : output ∈ writes) (inside : output.Contains a) (ordinary : p.ordinary (p.physical a)) :
    Frame p writes s (patchByte t (p.physical a) v) := by
  refine ⟨⟨frame.stable.registers, frame.stable.ram.trans (p.frame_insert t a v ordinary),
    frame.stable.tags, frame.stable.effects, frame.stable.cycles, frame.stable.choices⟩, ?_⟩
  intro physical outside
  have apart : (p.physical a).toNat ≠ physical.toNat := by
    intro eq
    apply outside
    exact ⟨output, member, a, inside, BitVec.eq_of_toNat_eq eq⟩
  simpa [patchByte, Std.ExtHashMap.getElem?_insert, apart] using frame.outside physical outside

theorem Frame.view_outside {p : Placement} {writes : List Region} {s t : Machine}
    (frame : Frame p writes s t) (a : Address)
    (apart : ∀ r ∈ writes, ∀ b, r.Contains b → p.physical b ≠ p.physical a) :
    (p.view t).byteAt a = (p.view s).byteAt a := by
  have outside : ¬Backed p writes (p.physical a) := by
    rintro ⟨r, member, b, inside, eq⟩
    exact apart r member b inside eq
  change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [frame.outside _ outside]

/-- The real eight-byte Sail store preserves the same RAM mapping frame. -/
theorem Frame.patchWord {p : Placement} {s t : Machine} {a : Address} {writes : List Region} {output : Region}
    (member : output ∈ writes)
    (contiguous : ∀ i < 8, p.physical (a + BitVec.ofNat 64 i) = p.physical a + BitVec.ofNat 64 i)
    (ordinary : ∀ b, output.Contains b → p.ordinary (p.physical b))
    (frame : Frame p writes s t) (word : Address) (inside : Span output a 8) :
    Frame p writes s (patchWord t (p.physical a) word) := by
  have go (indices : List Nat) (valid : ∀ i ∈ indices, i < 8) (state : Machine)
      (current : Frame p writes s state) :
      Frame p writes s (indices.foldl (fun m i => patchByte m (p.physical a + BitVec.ofNat 64 i)
        ((word >>> (8 * i)).setWidth 8)) state) := by
    induction indices generalizing state with
    | nil => exact current
    | cons i rest ih =>
      have bound : i < 8 := valid i (by simp)
      have inOutput := inside i bound
      have physical := contiguous i bound
      have next : Frame p writes s (patchByte state (p.physical a + BitVec.ofNat 64 i)
          ((word >>> (8 * i)).setWidth 8)) := by
        rw [← physical]
        exact current.patch (a + BitVec.ofNat 64 i) _ member inOutput (ordinary _ inOutput)
      exact ih (fun j included => valid j (by simp [included])) _ next
  unfold Libp2p.VarintPut.RISCV64.patchWord
  exact go (List.range 8) (by intro i member; simpa using member) t frame

end Libp2p.ByteComparison.RISCV64
