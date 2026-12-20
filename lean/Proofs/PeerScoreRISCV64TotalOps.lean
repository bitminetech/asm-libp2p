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

theorem fld104 (e : Boundary c p s) (l : Live c p s t 104) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 0) x) :
    Step c p s t f 104 105 (some (base + 0,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 22) 0 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 0,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc105 (e : Boundary c p s) (l : Live c p s t 105) (f : File) :
    Step c p s t f 105 106 none (setD f 17 (multiplied (f 1) (f 11))) :=
  l.binary e f .product 1 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc106 (e : Boundary c p s) (l : Live c p s t 106) (f : File) :
    Step c p s t f 106 107 none (setD f 0 (accumulated (f 0) (f 17))) :=
  l.binary e f .total 0 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def sumTopicEvents (c : Call) (params : Word) : List Observation :=
  [event c.base 104 (some (params + 0,8)),
   event c.base 105,
   event c.base 106]

theorem sumTopic (e : Boundary c p s) (l : Live c p s t 104) (f : File)
    { params weight : Word }
    (r22 : t.regs.get? .x22 = some params)
    (arg104 : Operand c p t (params + 0) weight)
    : ∃ u g, Segment c.base c.caller t f (sumTopicEvents c params) u g ∧
      Live c p s u 107 ∧ Preserves t u ∧
      g 0 = (accumulated (f 0) (multiplied (f 1) weight)) := by
  let f105 := setD f 11 weight
  obtain ⟨t105,run104,pr104,l105⟩ := (fld104 e l f r22 arg104).next
  have keep105 := pr104
  let f106 := setD f105 17 (multiplied (f105 1) (f105 11))
  obtain ⟨t106,run105,pr105,l106⟩ := (calc105 e l105 f105).next
  have keep106 := keep105.trans pr105
  let f107 := setD f106 0 (accumulated (f106 0) (f106 17))
  obtain ⟨t107,run106,pr106,l107⟩ := (calc106 e l106 f106).next
  have keep107 := keep106.trans pr106
  refine ⟨t107,f107,((run104.append run105).append run106),l107,keep107,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
