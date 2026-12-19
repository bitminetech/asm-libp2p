import Proofs.CtlPruneRISCV64Name
import Proofs.CtlPruneRISCV64BadName
import Proofs.CtlPruneRISCV64Extension
import Proofs.CtlPruneRISCV64BadDelay
import Proofs.CtlPruneRISCV64ShortDelay
import Proofs.CtlPruneRISCV64LongDelay
import Models.CtlPruneRISCV64Loop
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

theorem update (e : Boundary c p s) (h : Advanced c p s t pos f) :
    ∃ u, Segment c.base c.caller t (updateEvents c (answer c pos)) u ∧
      Cursor c p s u (pos+(answer c pos).next.toNat) (accept f pos (answer c pos)) := by
  unfold updateEvents accept
  simp only [show (7#64) = (7 : Word) from rfl]
  by_cases k1 : (answer c pos).key >>> 3 = 1
  · rw [if_pos k1,if_pos k1]
    by_cases w2 : (answer c pos).key &&& 7 = 2
    · rw [if_pos w2,if_pos w2]; exact namePath e h k1 w2
    · rw [if_neg w2,if_neg w2]; exact badNamePath e h k1 w2
  rw [if_neg k1,if_neg k1]
  by_cases k3 : (answer c pos).key >>> 3 = 3
  · rw [if_pos k3,if_pos k3]
    by_cases w0 : (answer c pos).key &&& 7 = 0
    · rw [if_pos w0,if_pos w0]
      by_cases small : (answer c pos).value < 86400
      · rw [if_pos small]; exact shortDelayPath e h k1 k3 w0 small
      · rw [if_neg small]; exact longDelayPath e h k1 k3 w0 small
    · rw [if_neg w0,if_neg w0]; exact badDelayPath e h k1 k3 w0
  · rw [if_neg k3,if_neg k3]; exact extensionPath e h k1 k3

theorem updateCost (c : Call) (r : PbNext.Response) : (updateEvents c r).length ≤ 22 := by
  unfold updateEvents
  simp only [nameEvents,badNameEvents,extensionEvents,badDelayEvents,shortDelayEvents,longDelayEvents]
  split <;> split <;> try rfl
  all_goals repeat' first | split | simp

theorem parserCost {xs : List PbNext.Label} (run : ScanRun c p pos s t xs) :
    (parserTrace c pos xs).length ≤ 568 := by
  exact PbNext.RISCV64.cost (c:=c.scan pos) run.schedule

end Libp2p.CtlPrune.RISCV64
