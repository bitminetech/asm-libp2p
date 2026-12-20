import Proofs.MplexFrameRISCV64Scratch
noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem nestedStack (h : c.nested x) : c.stackBytes x := covers.within h (by decide)

def Beyond (c : Call) (m n : Arm64.Memory) :=
  ∀ x, ¬(c.nested x ∨ c.a.writes x) → n.read8 x = m.read8 x

theorem shield (e : Boundary c p s) (h : Beyond c m n) (k : Nat)
    (slot : c.localWord (c.frame + word k)) (fit : k+8 ≤ 256) :
    n.read64 (c.frame + word k) = m.read64 (c.frame + word k) := by
  apply Unchanged.whole
  intro y hy
  apply h
  rintro (hn|hw)
  · exact e.splitStack y (hy.slice (by omega)) hn
  · exact e.stackApart _ (e.slot _ slot y hy) (Args.writesData hw)

theorem Slots.keep (e : Boundary c p s) (f : Slots c s m) (h : Beyond c m n) :
    Slots c s n := by
  apply f.retain
  intro j lo hi a
  exact shield e h j ⟨j,lo,by omega,a,rfl⟩ (by omega)

theorem asByte (e : Boundary c p s) (eq : u.mem[x.toNat]? = t.mem[x.toNat]?) :
    (view p u).read8 x = (view p t).read8 x := by
  change u.mem.get? x.toNat = t.mem.get? x.toNat at eq
  simp only [view,Arm64.Memory.ofFn,Arm64.Memory.read8,Placement.view,e.flat,eq]

theorem chainControl {f m g n a b} (h : BehaviourPenalty.RISCV64.Control f m g n)
    (k : BehaviourPenalty.RISCV64.Control g n a b) : BehaviourPenalty.RISCV64.Control f m a b := by
  induction k with
  | same => exact h
  | flags _ bits ih => exact .flags ih bits

theorem chainStable (h : Stable p s t) (z : Stable p t u) : Stable p s u :=
  ⟨fun j a b d => (z.registers j a b d).trans (h.registers j a b d),
    z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.ordinary,chainControl h.control z.control⟩

theorem viewEq (h : u.mem = t.mem) : view p u = view p t := by
  simp only [view,Placement.view,h]



end Libp2p.MplexFrame.RISCV64
