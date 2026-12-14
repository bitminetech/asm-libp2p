import Proofs.PeerFindRISCV64Control
import Proofs.PeerFindRISCV64Load
import Proofs.PeerFindRISCV64Store

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open ByteComparison.RISCV64 (Backed)
open Copy.RISCV64 (Peer applyPeers)
open VarintLength.RISCV64 (patchWord patchByte)

/-- Temporaries used by the lookup and the two linked callees. The saved
registers are restored separately at the return boundary. -/
def localRegister (r : Register) : Bool :=
  ByteComparison.RISCV64.localRegister r ||
    match r with
    | .x8 | .x9 | .x13 | .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
    | _ => false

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

theorem Stable.compare {p : Placement} {s t : Machine}
    (h : ByteComparison.RISCV64.Stable p s t) : Stable p s t :=
  ⟨fun r fixed => h.registers r (Bool.or_eq_false_iff.mp fixed).1,
    h.ram, h.tags, h.effects, h.cycles, h.choices⟩

theorem Stable.stage {p : Placement} {s t : Machine} (h : Stable p s t) (base : Address) (i : Index) :
    Stable p s (prepare base i t) :=
  h.trans (Stable.putLocal _ _ .nextPC rfl _)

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

theorem Frame.refl (p : Placement) (ws : List Region) (s : Machine) : Frame p ws s s :=
  ⟨Stable.refl p s, fun _ _ => rfl⟩

theorem Frame.compare {p : Placement} {s t : Machine} {ws : List Region}
    (h : ByteComparison.RISCV64.Frame p ws s t) : Frame p ws s t :=
  ⟨Stable.compare h.stable,h.outside⟩

theorem Frame.view_outside {p : Placement} {writes : List Region} {s t : Machine}
    (frame : Frame p writes s t) (a : Address)
    (apart : ∀ r ∈ writes, ∀ b, r.Contains b → p.physical b ≠ p.physical a) :
    (p.view t).byteAt a = (p.view s).byteAt a := by
  have outside : ¬Backed p writes (p.physical a) := by
    rintro ⟨r, member, b, inside, eq⟩
    exact apart r member b inside eq
  change (t.mem[(p.physical a).toNat]?).getD 0 = (s.mem[(p.physical a).toNat]?).getD 0
  rw [frame.outside _ outside]


variable {p : Placement} {ws : List Region} {s t : Machine}

theorem Frame.widen {more : List Region} (frame : Frame p ws s t)
    (cover : ∀ x, Backed p ws x → Backed p more x) : Frame p more s t :=
  ⟨frame.stable,fun x apart => frame.outside x (fun mem => apart (cover x mem))⟩

theorem Frame.reg (frame : Frame p ws s t) (b : Address) (i : Index) (r : G) (v : Address) :
    Frame p ws s (regStep b i r v t) := by
  have localReg : localRegister r.reg = true := by cases r <;> rfl
  exact ((frame.trans (Frame.putLocal _ _ _ .nextPC rfl _)).trans
    (Frame.putLocal _ _ _ r.reg localReg (r.cast v))).trans (Frame.putLocal _ _ _ .PC rfl _)

theorem Frame.jump (frame : Frame p ws s t) (b : Address) (i : Index) (dest : Address) :
    Frame p ws s (go b i dest t) :=
  ((frame.trans (Frame.putLocal _ _ _ .nextPC rfl _)).trans
    (Frame.putLocal _ _ _ .nextPC rfl _)).trans (Frame.putLocal _ _ _ .PC rfl _)

theorem Frame.next (frame : Frame p ws s t) (b : Address) (i : Index) :
    Frame p ws s (fall b i t) :=
  (frame.trans (Frame.putLocal _ _ _ .nextPC rfl _)).trans (Frame.putLocal _ _ _ .PC rfl _)

theorem Frame.call (frame : Frame p ws s t) (b : Address) :
    Frame p ws s (compareEntry b t) :=
  (((frame.trans (Frame.putLocal _ _ _ .nextPC rfl _)).trans
    (Frame.putLocal _ _ _ .nextPC rfl _)).trans
      (Frame.putLocal _ _ _ .x1 rfl _)).trans (Frame.putLocal _ _ _ .PC rfl _)

theorem Frame.store {r : Region} {a : Address} (frame : Frame p ws s t) (b : Address) (i : Index)
    (word : Address) (member : r ∈ ws) (inside : Span r a 8)
    (contiguous : ∀ n < 8, p.physical (a + BitVec.ofNat 64 n) = p.physical a + BitVec.ofNat 64 n)
    (ordinary : ∀ x, r.Contains x → p.ordinary (p.physical x)) :
    Frame p ws s (storeStep b i (p.physical a) word t) := by
  have start : ByteComparison.RISCV64.Frame p ws t (prepare b i t) :=
    .putLocal _ _ _ .nextPC rfl _
  have store := ByteComparison.RISCV64.Frame.patchWord member contiguous ordinary start word inside
  exact (frame.trans (Frame.compare store)).trans (Frame.putLocal _ _ _ .PC rfl _)

#print axioms Frame.store
#print axioms Frame.reg

end Libp2p.PeerFind.RISCV64
