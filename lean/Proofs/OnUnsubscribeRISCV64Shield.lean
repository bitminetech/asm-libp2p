import Models.OnUnsubscribeRISCV64Calls
import Proofs.OnUnsubscribeRISCV64Position
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem nestedStack (h : c.nested x) : c.stackBytes x := covers.within h (by decide)

def Beyond (c : Call) (m n : Arm64.Memory) :=
  ∀ x, ¬(c.nested x ∨ c.a.writes x) → n.read8 x = m.read8 x

theorem shield (e : Boundary c p s) (h : Beyond c m n) (k : Nat)
    (slot : c.localWord (c.frame + word k)) (fit : k+8 ≤ 128) :
    n.read64 (c.frame + word k) = m.read64 (c.frame + word k) := by
  apply Unchanged.whole
  intro y hy
  apply h
  rintro (hn|hw)
  · exact e.splitStack y (hy.slice (by omega)) hn
  · exact e.stackApart _ (e.slot _ slot y hy) (Args.writesData hw)

theorem Slots.keep (e : Boundary c p s) (f : Slots c s m) (h : Beyond c m n) :
    Slots c s n := by
  refine ⟨?_ ,?_ ,?_ ⟩
  · exact (shield e h 8 (.inl rfl) (by decide)).trans f.link
  · exact (shield e h 16 (.inr (.inl rfl)) (by decide)).trans f.state
  · exact (shield e h 112 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))))) (by decide)).trans f.now

theorem Pending.keep (e : Boundary c p s) (f : Pending c m i j) (h : Beyond c m n) :
    Pending c n i j := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact (shield e h 24 (.inr (.inr (.inl rfl))) (by decide)).trans f.place
  · exact (shield e h 88 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by decide)).trans f.which
  · exact (shield e h 72 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by decide)).trans f.offset
  · exact (shield e h 56 (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by decide)).trans f.first
  · exact (shield e h 64 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by decide)).trans f.total
  · exact (shield e h 40 (.inr (.inr (.inr (.inr (.inl rfl))))) (by decide)).trans f.stride
  · exact (shield e h 96 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by decide)).trans f.time
  · exact (shield e h 104 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))))) (by decide)).trans f.duration
  · exact (shield e h 32 (.inr (.inr (.inr (.inl rfl)))) (by decide)).trans f.cellPos
  · exact (shield e h 48 (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) (by decide)).trans f.remaining
  · exact (shield e h 80 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by decide)).trans f.peer

theorem Broadcast.keep (e : Boundary c p s) (f : Broadcast c m i) (h : Beyond c m n) :
    Broadcast c n i := by
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  · exact (shield e h 24 (.inr (.inr (.inl rfl))) (by decide)).trans f.place
  · exact (shield e h 72 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))) (by decide)).trans f.offset
  · exact (shield e h 56 (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) (by decide)).trans f.first
  · exact (shield e h 64 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (by decide)).trans f.total
  · exact (shield e h 80 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))) (by decide)).trans f.zero80
  · exact (shield e h 88 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))))) (by decide)).trans f.zero88
  · exact (shield e h 96 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))) (by decide)).trans f.zero96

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


end Libp2p.OnUnsubscribe.RISCV64
