import Proofs.CtlPruneRISCV64Invoke
import Models.CtlPruneRISCV64Leave
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos i : Nat}

theorem nestedStack (h : c.nested x) : c.stackBytes x := covers.within h (by decide)

theorem shield (e : Boundary c p s) (k : savedSlot c x) (hx : covers x 8 y) :
    ¬(c.nested y ∨ c.a.writes y) := by
  rintro (hn|hw)
  · exact e.splitStack y (savedFrame k hx) hn
  · exact e.stackApart _ (e.slot x (savedLocal k) y hx) (Args.writesData hw)

theorem offset {b : Word} {n : Nat} (h : (Region.mk b n).Contains x) :
    covers b n x := by
  change b.toNat ≤ x.toNat ∧ x.toNat < b.toNat+n at h
  refine ⟨x.toNat-b.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat]
  have small := x.isLt
  rw [Nat.mod_eq_of_lt (show x.toNat-b.toNat < 2^64 by omega),
    Nat.add_sub_of_le h.1,Nat.mod_eq_of_lt small]

theorem privateStack (h : (c.leave i).stackBytes x) : c.nested x := by
  rcases h with hl|hr
  · have k : covers (c.frame-32) 32 x := offset hl
    apply covers.slice (i:=48) (n:=32) _ (by decide)
    simpa only [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k
  · have k : covers (c.frame-32-48) 48 x := offset hr
    apply covers.within (n:=48) _ (by decide)
    simpa [word,BitVec.sub_eq_add_neg,BitVec.add_assoc] using k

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
    z.choices.trans h.choices,h.ordinary.trans z.ordinary,chainControl h.control z.control,
    fun hs => z.initialized (h.initialized hs)⟩

theorem removeBytes (found : CtlPrune.target c.a.q = some i)
    (active : joined (c.a.q.row i)) (w : MeshRemove.RISCV64.Call.owned (c.leave i) x) :
    c.nested x ∨ c.a.writes x := by
  rcases w with hl|⟨a,ha,j,hj,eq⟩|hr
  · exact .inl (privateStack (c:=c) (i:=i) (.inl hl))
  · refine .inr ⟨i,found,.inr ⟨active,?_⟩⟩
    rcases ha with rfl|rfl|rfl
    · exact .inr (.inl ⟨j,hj,eq⟩)
    · exact .inr (.inr ⟨j,hj,eq⟩)
    · exact .inl ⟨j,hj,eq⟩
  · exact .inl (privateStack (c:=c) (i:=i) (.inr hr))

end Libp2p.CtlPrune.RISCV64
