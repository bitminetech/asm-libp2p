import Proofs.PeerScoreRISCV64Operands

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}

theorem fld99 (e : Boundary c p s) (l : Live c p s t 99) (f : File) {base x : Word}
    (ptr : t.regs.get? .x23 = some base) (arg : Operand c p t (base + 48) x) :
    Step c p s t f 99 100 (some (base + 48,8)) (setD f 10 x) := by
  refine l.fld e f (.Regidx 23) 48 .left rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg23 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x23).map fun v => (v + 48,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc100 (e : Boundary c p s) (l : Live c p s t 100) (f : File) :
    Step c p s t f 100 101 none (setD f 10 (multiplied (f 10) (f 10))) :=
  l.binary e f .left 10 10 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem fld101 (e : Boundary c p s) (l : Live c p s t 101) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 120) x) :
    Step c p s t f 101 102 (some (base + 120,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 22) 120 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 120,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc102 (e : Boundary c p s) (l : Live c p s t 102) (f : File) :
    Step c p s t f 102 103 none (setD f 17 (multiplied (f 10) (f 11))) :=
  l.binary e f .product 10 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc103 (e : Boundary c p s) (l : Live c p s t 103) (f : File) :
    Step c p s t f 103 104 none (setD f 1 (accumulated (f 1) (f 17))) :=
  l.binary e f .subtotal 1 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def invalidTermsEvents (c : Call) (cell params : Word) : List Observation :=
  [event c.base 99 (some (cell + 48,8)),
   event c.base 100,
   event c.base 101 (some (params + 120,8)),
   event c.base 102,
   event c.base 103]

theorem invalidTerms (e : Boundary c p s) (l : Live c p s t 99) (f : File)
    { cell params invalid invalidWeight : Word }
    (r23 : t.regs.get? .x23 = some cell)
    (r22 : t.regs.get? .x22 = some params)
    (arg99 : Operand c p t (cell + 48) invalid)
    (arg101 : Operand c p t (params + 120) invalidWeight)
    : ∃ u g, Segment c.base c.caller t f (invalidTermsEvents c cell params) u g ∧
      Live c p s u 104 ∧ Preserves t u ∧
      g 0 = (f 0) ∧
      g 1 = (accumulated (f 1) (multiplied (multiplied invalid invalid) invalidWeight)) := by
  let f100 := setD f 10 invalid
  obtain ⟨t100,run99,pr99,l100⟩ := (fld99 e l f r23 arg99).next
  have keep100 := pr99
  let f101 := setD f100 10 (multiplied (f100 10) (f100 10))
  obtain ⟨t101,run100,pr100,l101⟩ := (calc100 e l100 f100).next
  have keep101 := keep100.trans pr100
  let f102 := setD f101 11 invalidWeight
  obtain ⟨t102,run101,pr101,l102⟩ := (fld101 e l101 f101 ((keep101.gpr .x22 (by decide)).trans r22) (arg101.later keep101)).next
  have keep102 := keep101.trans pr101
  let f103 := setD f102 17 (multiplied (f102 10) (f102 11))
  obtain ⟨t103,run102,pr102,l103⟩ := (calc102 e l102 f102).next
  have keep103 := keep102.trans pr102
  let f104 := setD f103 1 (accumulated (f103 1) (f103 17))
  obtain ⟨t104,run103,pr103,l104⟩ := (calc103 e l103 f103).next
  have keep104 := keep103.trans pr103
  refine ⟨t104,f104,((((run99.append run100).append run101).append run102).append run103),l104,keep104,?_ ,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
