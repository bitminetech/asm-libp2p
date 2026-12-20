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

theorem fld77 (e : Boundary c p s) (l : Live c p s t 77) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 8) x) :
    Step c p s t f 77 78 (some (base + 8,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 22) 8 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 8,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc78 (e : Boundary c p s) (l : Live c p s t 78) (f : File) :
    Step c p s t f 78 79 none (setD f 17 (multiplied (f 10) (f 11))) :=
  l.binary e f .product 10 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc79 (e : Boundary c p s) (l : Live c p s t 79) (f : File) :
    Step c p s t f 79 80 none (setD f 1 (accumulated (f 1) (f 17))) :=
  l.binary e f .subtotal 1 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def timeTermsEvents (c : Call) (params : Word) : List Observation :=
  [event c.base 77 (some (params + 8,8)),
   event c.base 78,
   event c.base 79]

theorem timeTerms (e : Boundary c p s) (l : Live c p s t 77) (f : File)
    { params timeWeight : Word }
    (r22 : t.regs.get? .x22 = some params)
    (arg77 : Operand c p t (params + 8) timeWeight)
    : ∃ u g, Segment c.base c.caller t f (timeTermsEvents c params) u g ∧
      Live c p s u 80 ∧ Preserves t u ∧
      g 0 = (f 0) ∧
      g 1 = (accumulated (f 1) (multiplied (f 10) timeWeight)) := by
  let f78 := setD f 11 timeWeight
  obtain ⟨t78,run77,pr77,l78⟩ := (fld77 e l f r22 arg77).next
  have keep78 := pr77
  let f79 := setD f78 17 (multiplied (f78 10) (f78 11))
  obtain ⟨t79,run78,pr78,l79⟩ := (calc78 e l78 f78).next
  have keep79 := keep78.trans pr78
  let f80 := setD f79 1 (accumulated (f79 1) (f79 17))
  obtain ⟨t80,run79,pr79,l80⟩ := (calc79 e l79 f79).next
  have keep80 := keep79.trans pr79
  refine ⟨t80,f80,((run77.append run78).append run79),l80,keep80,?_ ,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
