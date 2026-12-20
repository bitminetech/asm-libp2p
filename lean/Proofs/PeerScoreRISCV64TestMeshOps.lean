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

theorem fld82 (e : Boundary c p s) (l : Live c p s t 82) (f : File) {base x : Word}
    (ptr : t.regs.get? .x23 = some base) (arg : Operand c p t (base + 32) x) :
    Step c p s t f 82 83 (some (base + 32,8)) (setD f 10 x) := by
  refine l.fld e f (.Regidx 23) 32 .left rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg23 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x23).map fun v => (v + 32,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem fld83 (e : Boundary c p s) (l : Live c p s t 83) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 72) x) :
    Step c p s t f 83 84 (some (base + 72,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 22) 72 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 72,8)⟩ : Observation) = _
    rw [ptr]
    rfl

def meshFieldsEvents (c : Call) (cell params : Word) : List Observation :=
  [event c.base 82 (some (cell + 32,8)),
   event c.base 83 (some (params + 72,8))]

theorem meshFields (e : Boundary c p s) (l : Live c p s t 82) (f : File)
    { cell params deliveries threshold : Word }
    (r23 : t.regs.get? .x23 = some cell)
    (r22 : t.regs.get? .x22 = some params)
    (arg82 : Operand c p t (cell + 32) deliveries)
    (arg83 : Operand c p t (params + 72) threshold)
    : ∃ u g, Segment c.base c.caller t f (meshFieldsEvents c cell params) u g ∧
      Live c p s u 84 ∧ Preserves t u ∧
      g 0 = (f 0) ∧
      g 1 = (f 1) ∧
      g 10 = deliveries ∧
      g 11 = threshold := by
  let f83 := setD f 10 deliveries
  obtain ⟨t83,run82,pr82,l83⟩ := (fld82 e l f r23 arg82).next
  have keep83 := pr82
  let f84 := setD f83 11 threshold
  obtain ⟨t84,run83,pr83,l84⟩ := (fld83 e l83 f83 ((keep83.gpr .x22 (by decide)).trans r22) (arg83.later keep83)).next
  have keep84 := keep83.trans pr83
  refine ⟨t84,f84,(run82.append run83),l84,keep84,?_ ,?_ ,?_ ,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
