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

theorem fld121 (e : Boundary c p s) (l : Live c p s t 121) (f : File) {base x : Word}
    (ptr : t.regs.get? .x9 = some base) (arg : Operand c p t (base + 120) x) :
    Step c p s t f 121 122 (some (base + 120,8)) (setD f 10 x) := by
  refine l.fld e f (.Regidx 9) 120 .left rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg9 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x9).map fun v => (v + 120,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem fld122 (e : Boundary c p s) (l : Live c p s t 122) (f : File) {base x : Word}
    (ptr : t.regs.get? .x25 = some base) (arg : Operand c p t (base + 992) x) :
    Step c p s t f 122 123 (some (base + 992,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 25) 992 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x25).map fun v => (v + 992,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc123 (e : Boundary c p s) (l : Live c p s t 123) (f : File) :
    Step c p s t f 123 124 none (setD f 17 (multiplied (f 10) (f 11))) :=
  l.binary e f .product 10 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc124 (e : Boundary c p s) (l : Live c p s t 124) (f : File) :
    Step c p s t f 124 125 none (setD f 0 (accumulated (f 0) (f 17))) :=
  l.binary e f .total 0 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def appTermsEvents (c : Call) (peer state : Word) : List Observation :=
  [event c.base 121 (some (peer + 120,8)),
   event c.base 122 (some (state + 992,8)),
   event c.base 123,
   event c.base 124]

theorem appTerms (e : Boundary c p s) (l : Live c p s t 121) (f : File)
    { peer state app appWeight : Word }
    (r9 : t.regs.get? .x9 = some peer)
    (r25 : t.regs.get? .x25 = some state)
    (arg121 : Operand c p t (peer + 120) app)
    (arg122 : Operand c p t (state + 992) appWeight)
    : ∃ u g, Segment c.base c.caller t f (appTermsEvents c peer state) u g ∧
      Live c p s u 125 ∧ Preserves t u ∧
      g 0 = (accumulated (f 0) (multiplied app appWeight)) := by
  let f122 := setD f 10 app
  obtain ⟨t122,run121,pr121,l122⟩ := (fld121 e l f r9 arg121).next
  have keep122 := pr121
  let f123 := setD f122 11 appWeight
  obtain ⟨t123,run122,pr122,l123⟩ := (fld122 e l122 f122 ((keep122.gpr .x25 (by decide)).trans r25) (arg122.later keep122)).next
  have keep123 := keep122.trans pr122
  let f124 := setD f123 17 (multiplied (f123 10) (f123 11))
  obtain ⟨t124,run123,pr123,l124⟩ := (calc123 e l123 f123).next
  have keep124 := keep123.trans pr123
  let f125 := setD f124 0 (accumulated (f124 0) (f124 17))
  obtain ⟨t125,run124,pr124,l125⟩ := (calc124 e l124 f124).next
  have keep125 := keep124.trans pr124
  refine ⟨t125,f125,(((run121.append run122).append run123).append run124),l125,keep125,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
