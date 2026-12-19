import Proofs.ScoreMeshLeaveRISCV64Transfer
import Proofs.ScoreDecayRISCV64RegisterFile

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

theorem registerFile (h : ScoreDecay.RegisterFile.Total t) : ScoreInvalid.RISCV64.Initialized t := by
  intro i
  have same : ∀ k : BitVec 5, (Decay.RISCV64.physicalReg k.toNat).1 =
      (BehaviourPenalty.RISCV64.physicalReg k.toNat).1 := by decide +kernel
  have defined (k : BitVec 5) (nz : k ≠ 0#5) :
      ∃ v, t.regs.get? (BehaviourPenalty.RISCV64.physicalReg k.toNat).1 = some v := by
    rw [← same]
    have ok := h (.Regidx k)
    let r := Decay.RISCV64.physicalReg k.toNat
    change (if k = 0#5 then some 0#64 else (t.regs.get? r.1).map (cast r.2)).isSome = true at ok
    simp only [if_neg nz,Option.isSome_map] at ok
    exact Option.isSome_iff_exists.mp ok
  by_cases zero : i = 0#5
  · subst i;exact defined 31 (by decide)
  exact defined i zero

theorem keepAcross {a b f : Option (BitVec 32)} {x y : Option (BitVec 64)}
    (first : BehaviourPenalty.RISCV64.Control a x b y)
    {z : Option (BitVec 64)} (next : Decay.RISCV64.Control b y f z) :
    BehaviourPenalty.RISCV64.Control a x f z := by
  induction next with
  | same => exact first
  | flags prior bits ih => exact .flags ih bits

theorem returned (l : Stable p s t) (d : Decay.RISCV64.Stable p t u)
    (total : ScoreDecay.RegisterFile.Total u) : Stable p s u := by
  refine ⟨?_,d.kept.tags.trans l.tags,d.kept.effects.trans l.effects,d.kept.cycles.trans l.cycles,
    d.kept.choices.trans l.choices,l.ordinary.trans d.ram,keepAcross l.control d.control,
    fun _ => registerFile total⟩
  intro r keep fc ms
  refine (d.kept.registers r ?_).trans (l.registers r keep fc ms)
  have subset : ∀ r, volatile r = false → r ≠ .fcsr → r ≠ .mstatus →
      Decay.RISCV64.volatile r = false := by intro r;cases r <;> decide
  exact subset r keep fc ms

theorem keepChild (e : Boundary c p s) (d : Frame c p s t) :
    Decay.RISCV64.ImageMapped (p.view t) c.child.base := by
  intro j hj
  have len : Decay.RISCV64.imageBits.length ≤ Decay.RISCV64.executableExtent := by decide +kernel
  exact (Delta.outside e d (fun _ h => .inl h) (.inr (.inr (.inr ⟨j,
    Nat.lt_of_lt_of_le hj len,rfl⟩)))).trans (e.body _ hj)

def product (d : Word) := (Decay.canonicalProduct d d).1
def productFlags (d : Word) := Decay.RISCV64.raisedFlags (Decay.canonical d d 0).2

theorem squareValue (d : Word) : (Decay.canonical d d 0).1 = product d := by
  unfold Decay.canonical product
  cases Decay.canonicalProduct d d
  dsimp only [Decay.update,Decay.below]
  simp [show Decay.magnitude 0#64 = 0 by rfl]

theorem invoke (st : Stable p s t)
    (g : Decay.RISCV64.Entry c.child p t) {d : Word}
    (a : loadWord p t c.frame = d) (b : loadWord p t (c.frame+8) = d)
    (zero : loadWord p t (c.frame+16) = 0) :
    ∃ u, Decay.RISCV64.Run c.child p t u ∧ Stable p s u ∧
      u.regs.get? .PC = some c.child.back ∧ u.regs.get? .x2 = t.regs.get? .x2 ∧
      u.mem = (storeWord p t c.frame (product d)).mem ∧
      controls u = raised (controls t) (productFlags d) := by
  obtain ⟨u,run,pc,det,_⟩ := Decay.RISCV64.equal.termination _ _ _ g
  obtain ⟨m,r0,_,mem,_⟩ := Decay.RISCV64.equal.reference _ _ _ g
  obtain ⟨l,r1,safe,fl⟩ := Decay.RISCV64.equal.effects _ _ _ g
  obtain ⟨n,r2,total⟩ := ScoreDecay.RegisterFile.run_entry g
  rw [det _ r0] at mem
  rw [det _ r1] at safe fl
  rw [det _ r2] at total
  have ref : Decay.RISCV64.reference c.child p t = Decay.canonical d d 0 := by
    change Decay.canonical (loadWord p t c.frame) (loadWord p t (c.frame+8))
      (loadWord p t (c.frame+16)) = _
    rw [a,b,zero]
  refine ⟨u,run,returned st safe total,pc,safe.kept.registers _ rfl,?_,?_⟩
  · unfold Decay.RISCV64.referenceMemory at mem
    rw [ref,squareValue] at mem
    exact mem
  · obtain ⟨ctl,status,fc,ms,both⟩ := fl
    rw [controls,controls,fc,ms]
    dsimp only at both
    rw [ref] at both
    exact Prod.ext both.1 both.2

end Libp2p.ScoreMeshLeave.RISCV64
