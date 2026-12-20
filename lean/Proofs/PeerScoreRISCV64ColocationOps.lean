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

theorem calc136 (e : Boundary c p s) (l : Live c p s t 136) (f : File) :
    Step c p s t f 136 137 none (setD f 10 (multiplied (f 10) (f 10))) :=
  l.binary e f .left 10 10 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem fld137 (e : Boundary c p s) (l : Live c p s t 137) (f : File) {base x : Word}
    (ptr : t.regs.get? .x25 = some base) (arg : Operand c p t (base + 1000) x) :
    Step c p s t f 137 138 (some (base + 1000,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 25) 1000 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x25).map fun v => (v + 1000,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc138 (e : Boundary c p s) (l : Live c p s t 138) (f : File) :
    Step c p s t f 138 139 none (setD f 17 (multiplied (f 10) (f 11))) :=
  l.binary e f .product 10 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc139 (e : Boundary c p s) (l : Live c p s t 139) (f : File) :
    Step c p s t f 139 140 none (setD f 0 (accumulated (f 0) (f 17))) :=
  l.binary e f .total 0 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def ipTermsEvents (c : Call) (state : Word) : List Observation :=
  [event c.base 136,
   event c.base 137 (some (state + 1000,8)),
   event c.base 138,
   event c.base 139]

theorem ipTerms (e : Boundary c p s) (l : Live c p s t 136) (f : File)
    { state ipWeight : Word }
    (r25 : t.regs.get? .x25 = some state)
    (arg137 : Operand c p t (state + 1000) ipWeight)
    : ∃ u g, Segment c.base c.caller t f (ipTermsEvents c state) u g ∧
      Live c p s u 140 ∧ Preserves t u ∧
      g 0 = (accumulated (f 0) (multiplied (multiplied (f 10) (f 10)) ipWeight)) := by
  let f137 := setD f 10 (multiplied (f 10) (f 10))
  obtain ⟨t137,run136,pr136,l137⟩ := (calc136 e l f).next
  have keep137 := pr136
  let f138 := setD f137 11 ipWeight
  obtain ⟨t138,run137,pr137,l138⟩ := (fld137 e l137 f137 ((keep137.gpr .x25 (by decide)).trans r25) (arg137.later keep137)).next
  have keep138 := keep137.trans pr137
  let f139 := setD f138 17 (multiplied (f138 10) (f138 11))
  obtain ⟨t139,run138,pr138,l139⟩ := (calc138 e l138 f138).next
  have keep139 := keep138.trans pr138
  let f140 := setD f139 0 (accumulated (f139 0) (f139 17))
  obtain ⟨t140,run139,pr139,l140⟩ := (calc139 e l139 f139).next
  have keep140 := keep139.trans pr139
  refine ⟨t140,f140,(((run136.append run137).append run138).append run139),l140,keep140,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
