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

theorem calc144 (e : Boundary c p s) (l : Live c p s t 144) (f : File) :
    Step c p s t f 144 145 none (setD f 10 (difference (f 10) (f 11))) :=
  l.binary e f .left 10 11 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvSub x y)) rfl rfl rfl

theorem calc145 (e : Boundary c p s) (l : Live c p s t 145) (f : File) :
    Step c p s t f 145 146 none (setD f 10 (multiplied (f 10) (f 10))) :=
  l.binary e f .left 10 10 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem fld146 (e : Boundary c p s) (l : Live c p s t 146) (f : File) {base x : Word}
    (ptr : t.regs.get? .x25 = some base) (arg : Operand c p t (base + 1016) x) :
    Step c p s t f 146 147 (some (base + 1016,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 25) 1016 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x25).map fun v => (v + 1016,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc147 (e : Boundary c p s) (l : Live c p s t 147) (f : File) :
    Step c p s t f 147 148 none (setD f 17 (multiplied (f 10) (f 11))) :=
  l.binary e f .product 10 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc148 (e : Boundary c p s) (l : Live c p s t 148) (f : File) :
    Step c p s t f 148 149 none (setD f 0 (accumulated (f 0) (f 17))) :=
  l.binary e f .total 0 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def penaltyTermsEvents (c : Call) (state : Word) : List Observation :=
  [event c.base 144,
   event c.base 145,
   event c.base 146 (some (state + 1016,8)),
   event c.base 147,
   event c.base 148]

theorem penaltyTerms (e : Boundary c p s) (l : Live c p s t 144) (f : File)
    { state behaviourWeight : Word }
    (r25 : t.regs.get? .x25 = some state)
    (arg146 : Operand c p t (state + 1016) behaviourWeight)
    : ∃ u g, Segment c.base c.caller t f (penaltyTermsEvents c state) u g ∧
      Live c p s u 149 ∧ Preserves t u ∧
      g 0 = (accumulated (f 0) (multiplied (multiplied (difference (f 10) (f 11)) (difference (f 10) (f 11))) behaviourWeight)) := by
  let f145 := setD f 10 (difference (f 10) (f 11))
  obtain ⟨t145,run144,pr144,l145⟩ := (calc144 e l f).next
  have keep145 := pr144
  let f146 := setD f145 10 (multiplied (f145 10) (f145 10))
  obtain ⟨t146,run145,pr145,l146⟩ := (calc145 e l145 f145).next
  have keep146 := keep145.trans pr145
  let f147 := setD f146 11 behaviourWeight
  obtain ⟨t147,run146,pr146,l147⟩ := (fld146 e l146 f146 ((keep146.gpr .x25 (by decide)).trans r25) (arg146.later keep146)).next
  have keep147 := keep146.trans pr146
  let f148 := setD f147 17 (multiplied (f147 10) (f147 11))
  obtain ⟨t148,run147,pr147,l148⟩ := (calc147 e l147 f147).next
  have keep148 := keep147.trans pr147
  let f149 := setD f148 0 (accumulated (f148 0) (f148 17))
  obtain ⟨t149,run148,pr148,l149⟩ := (calc148 e l148 f148).next
  have keep149 := keep148.trans pr148
  refine ⟨t149,f149,((((run144.append run145).append run146).append run147).append run148),l149,keep149,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
