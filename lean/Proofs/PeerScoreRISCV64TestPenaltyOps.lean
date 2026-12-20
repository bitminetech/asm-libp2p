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

theorem fld140 (e : Boundary c p s) (l : Live c p s t 140) (f : File) {base x : Word}
    (ptr : t.regs.get? .x9 = some base) (arg : Operand c p t (base + 128) x) :
    Step c p s t f 140 141 (some (base + 128,8)) (setD f 10 x) := by
  refine l.fld e f (.Regidx 9) 128 .left rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg9 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x9).map fun v => (v + 128,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem fld141 (e : Boundary c p s) (l : Live c p s t 141) (f : File) {base x : Word}
    (ptr : t.regs.get? .x25 = some base) (arg : Operand c p t (base + 1024) x) :
    Step c p s t f 141 142 (some (base + 1024,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 25) 1024 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x25).map fun v => (v + 1024,8)⟩ : Observation) = _
    rw [ptr]
    rfl

def penaltyFieldsEvents (c : Call) (peer state : Word) : List Observation :=
  [event c.base 140 (some (peer + 128,8)),
   event c.base 141 (some (state + 1024,8))]

theorem penaltyFields (e : Boundary c p s) (l : Live c p s t 140) (f : File)
    { peer state behaviour threshold : Word }
    (r9 : t.regs.get? .x9 = some peer)
    (r25 : t.regs.get? .x25 = some state)
    (arg140 : Operand c p t (peer + 128) behaviour)
    (arg141 : Operand c p t (state + 1024) threshold)
    : ∃ u g, Segment c.base c.caller t f (penaltyFieldsEvents c peer state) u g ∧
      Live c p s u 142 ∧ Preserves t u ∧
      g 0 = (f 0) ∧
      g 10 = behaviour ∧
      g 11 = threshold := by
  let f141 := setD f 10 behaviour
  obtain ⟨t141,run140,pr140,l141⟩ := (fld140 e l f r9 arg140).next
  have keep141 := pr140
  let f142 := setD f141 11 threshold
  obtain ⟨t142,run141,pr141,l142⟩ := (fld141 e l141 f141 ((keep141.gpr .x25 (by decide)).trans r25) (arg141.later keep141)).next
  have keep142 := keep141.trans pr141
  refine ⟨t142,f142,(run140.append run141),l142,keep142,?_ ,?_ ,?_ ⟩
  all_goals rfl

end Libp2p.PeerScore.RISCV64
