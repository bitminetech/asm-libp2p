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

theorem fld68 (e : Boundary c p s) (l : Live c p s t 68) (f : File) {base x : Word}
    (ptr : t.regs.get? .x22 = some base) (arg : Operand c p t (base + 24) x) :
    Step c p s t f 68 69 (some (base + 24,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 22) 24 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg22 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x22).map fun v => (v + 24,8)⟩ : Observation) = _
    rw [ptr]
    rfl

theorem fld109 (e : Boundary c p s) (l : Live c p s t 109) (f : File) {base x : Word}
    (ptr : t.regs.get? .x25 = some base) (arg : Operand c p t (base + 1040) x) :
    Step c p s t f 109 110 (some (base + 1040,8)) (setD f 11 x) := by
  refine l.fld e f (.Regidx 25) 1040 .right rfl arg.allowed arg.aligned (ptr:=base) rfl ?_ arg.value ?_ rfl
  · exact YamuxEmit.RISCV64.reg25 _ _ ((prepare_read (by decide)).trans ptr)
  · change (⟨_,_,(t.regs.get? .x25).map fun v => (v + 1040,8)⟩ : Observation) = _
    rw [ptr]
    rfl

end Libp2p.PeerScore.RISCV64
