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

theorem calc86 (e : Boundary c p s) (l : Live c p s t 86) (f : File) :
    Step c p s t f 86 87 none (setD f 10 (difference (f 11) (f 10))) :=
  l.binary e f .left 11 10 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvSub x y)) rfl rfl rfl

theorem calc87 (e : Boundary c p s) (l : Live c p s t 87) (f : File) :
    Step c p s t f 87 88 none (setD f 10 (multiplied (f 10) (f 10))) :=
  l.binary e f .left 10 10 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem fld88 (e : Boundary c p s) (l : Live c p s t 88) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 56) x) :
    Step c p s t f 88 89 (some (base + 56,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 22) 56 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 56,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc89 (e : Boundary c p s) (l : Live c p s t 89) (f : File) :
    Step c p s t f 89 90 none (setD f 17 (multiplied (f 10) (f 11))) :=
  l.binary e f .product 10 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc90 (e : Boundary c p s) (l : Live c p s t 90) (f : File) :
    Step c p s t f 90 91 none (setD f 1 (accumulated (f 1) (f 17))) :=
  l.binary e f .subtotal 1 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def meshTermsEvents (c : Call) (params : Word) : List Observation :=
  [event c.base 86,
   event c.base 87,
   event c.base 88 (some (params + 56,8)),
   event c.base 89,
   event c.base 90]

theorem meshTerms (e : Boundary c p s) (l : Live c p s t 86) (f : File)
    { params meshWeight : Word }
    (r22 : t.regs.get? .x22 = some params)
    (arg88 : Operand c p t (params + 56) meshWeight)
    : ∃ u g, Segment c.base c.caller t f (meshTermsEvents c params) u g ∧
      Live c p s u 91 ∧ Preserves t u ∧
      g 0 = (f 0) ∧
      g 1 = (accumulated (f 1) (multiplied (multiplied (difference (f 11) (f 10)) (difference (f 11) (f 10))) meshWeight)) := by
  let f87 := setD f 10 (difference (f 11) (f 10))
  obtain ⟨t87,run86,pr86,l87⟩ := (calc86 e l f).next
  have keep87 := pr86
  let f88 := setD f87 10 (multiplied (f87 10) (f87 10))
  obtain ⟨t88,run87,pr87,l88⟩ := (calc87 e l87 f87).next
  have keep88 := keep87.trans pr87
  let f89 := setD f88 11 meshWeight
  obtain ⟨t89,run88,pr88,l89⟩ := (fld88 e l88 f88 ((keep88.gpr .x22 (by decide)).trans r22) (arg88.later keep88)).next
  have keep89 := keep88.trans pr88
  let f90 := setD f89 17 (multiplied (f89 10) (f89 11))
  obtain ⟨t90,run89,pr89,l90⟩ := (calc89 e l89 f89).next
  have keep90 := keep89.trans pr89
  let f91 := setD f90 1 (accumulated (f90 1) (f90 17))
  obtain ⟨t91,run90,pr90,l91⟩ := (calc90 e l90 f90).next
  have keep91 := keep90.trans pr90
  refine ⟨t91,f91,((((run86.append run87).append run88).append run89).append run90),l91,keep91,?_ ,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
