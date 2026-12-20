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

theorem fld95 (e : Boundary c p s) (l : Live c p s t 95) (f : File) {base x : Word}
    (ptr : t.regs.get? .x23 = some base) (arg : Operand c p t (base + 40) x) :
    Step c p s t f 95 96 (some (base + 40,8)) (setD f 10 x) := by
  refine l.fld e f (.Regidx 23) 40 .left rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg23 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x23).map fun v => (v + 40,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem fld96 (e : Boundary c p s) (l : Live c p s t 96) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 104) x) :
    Step c p s t f 96 97 (some (base + 104,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 22) 104 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 104,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc97 (e : Boundary c p s) (l : Live c p s t 97) (f : File) :
    Step c p s t f 97 98 none (setD f 17 (multiplied (f 10) (f 11))) :=
  l.binary e f .product 10 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc98 (e : Boundary c p s) (l : Live c p s t 98) (f : File) :
    Step c p s t f 98 99 none (setD f 1 (accumulated (f 1) (f 17))) :=
  l.binary e f .subtotal 1 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def failureTermsEvents (c : Call) (cell params : Word) : List Observation :=
  [event c.base 95 (some (cell + 40,8)),
   event c.base 96 (some (params + 104,8)),
   event c.base 97,
   event c.base 98]

theorem failureTerms (e : Boundary c p s) (l : Live c p s t 95) (f : File)
    { cell params failure failureWeight : Word }
    (r23 : t.regs.get? .x23 = some cell)
    (r22 : t.regs.get? .x22 = some params)
    (arg95 : Operand c p t (cell + 40) failure)
    (arg96 : Operand c p t (params + 104) failureWeight)
    : ∃ u g, Segment c.base c.caller t f (failureTermsEvents c cell params) u g ∧
      Live c p s u 99 ∧ Preserves t u ∧
      g 0 = (f 0) ∧
      g 1 = (accumulated (f 1) (multiplied failure failureWeight)) := by
  let f96 := setD f 10 failure
  obtain ⟨t96,run95,pr95,l96⟩ := (fld95 e l f r23 arg95).next
  have keep96 := pr95
  let f97 := setD f96 11 failureWeight
  obtain ⟨t97,run96,pr96,l97⟩ := (fld96 e l96 f96 ((keep96.gpr .x22 (by decide)).trans r22) (arg96.later keep96)).next
  have keep97 := keep96.trans pr96
  let f98 := setD f97 17 (multiplied (f97 10) (f97 11))
  obtain ⟨t98,run97,pr97,l98⟩ := (calc97 e l97 f97).next
  have keep98 := keep97.trans pr97
  let f99 := setD f98 1 (accumulated (f98 1) (f98 17))
  obtain ⟨t99,run98,pr98,l99⟩ := (calc98 e l98 f98).next
  have keep99 := keep98.trans pr98
  refine ⟨t99,f99,(((run95.append run96).append run97).append run98),l99,keep99,?_ ,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
