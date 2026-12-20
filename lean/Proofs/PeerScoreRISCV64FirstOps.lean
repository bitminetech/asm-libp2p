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

theorem fld91 (e : Boundary c p s) (l : Live c p s t 91) (f : File) {base x : Word}
    (ptr : t.regs.get? .x23 = some base) (arg : Operand c p t (base + 24) x) :
    Step c p s t f 91 92 (some (base + 24,8)) (setD f 10 x) := by
  refine l.fld e f (.Regidx 23) 24 .left rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg23 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x23).map fun v => (v + 24,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem fld92 (e : Boundary c p s) (l : Live c p s t 92) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 32) x) :
    Step c p s t f 92 93 (some (base + 32,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 22) 32 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 32,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem calc93 (e : Boundary c p s) (l : Live c p s t 93) (f : File) :
    Step c p s t f 93 94 none (setD f 17 (multiplied (f 10) (f 11))) :=
  l.binary e f .product 10 11 (fun x y => Binary64.product (Decay.canonicalProduct x y)) rfl rfl rfl

theorem calc94 (e : Boundary c p s) (l : Live c p s t 94) (f : File) :
    Step c p s t f 94 95 none (setD f 1 (accumulated (f 1) (f 17))) :=
  l.binary e f .subtotal 1 17 (fun x y => Binary64.rounded (ScoreMeshLeave.Binary64.rvAdd x y)) rfl rfl rfl

def firstTermsEvents (c : Call) (cell params : Word) : List Observation :=
  [event c.base 91 (some (cell + 24,8)),
   event c.base 92 (some (params + 32,8)),
   event c.base 93,
   event c.base 94]

theorem firstTerms (e : Boundary c p s) (l : Live c p s t 91) (f : File)
    { cell params first firstWeight : Word }
    (r23 : t.regs.get? .x23 = some cell)
    (r22 : t.regs.get? .x22 = some params)
    (arg91 : Operand c p t (cell + 24) first)
    (arg92 : Operand c p t (params + 32) firstWeight)
    : ∃ u g, Segment c.base c.caller t f (firstTermsEvents c cell params) u g ∧
      Live c p s u 95 ∧ Preserves t u ∧
      g 0 = (f 0) ∧
      g 1 = (accumulated (f 1) (multiplied first firstWeight)) := by
  let f92 := setD f 10 first
  obtain ⟨t92,run91,pr91,l92⟩ := (fld91 e l f r23 arg91).next
  have keep92 := pr91
  let f93 := setD f92 11 firstWeight
  obtain ⟨t93,run92,pr92,l93⟩ := (fld92 e l92 f92 ((keep92.gpr .x22 (by decide)).trans r22) (arg92.later keep92)).next
  have keep93 := keep92.trans pr92
  let f94 := setD f93 17 (multiplied (f93 10) (f93 11))
  obtain ⟨t94,run93,pr93,l94⟩ := (calc93 e l93 f93).next
  have keep94 := keep93.trans pr93
  let f95 := setD f94 1 (accumulated (f94 1) (f94 17))
  obtain ⟨t95,run94,pr94,l95⟩ := (calc94 e l94 f94).next
  have keep95 := keep94.trans pr94
  refine ⟨t95,f95,(((run91.append run92).append run93).append run94),l95,keep95,?_ ,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
