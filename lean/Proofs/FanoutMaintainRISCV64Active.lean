import Proofs.FanoutMaintainRISCV64Reset
import Proofs.FanoutMaintainRISCV64Enter
import Proofs.FanoutMaintainChange
noncomputable section

namespace Libp2p.FanoutMaintain.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
theorem beginIntake (e : Boundary c p s) (h : Entered c p s t) (now : ¬expired c.a.q) :
    ∃ u, Segment c.base c.caller t (intakeEvents c) u ∧ ScanAt c p s u (c.base+112) c.a.q.degree ∧
      Inputs c.a (view p u).read64 (view p u).read32 (view p u).read8 := by
  have pc := h.ipAt
  rw [if_neg now] at pc
  have l : Live c p s t 27 := ⟨h.stable,loaded e h.frame,pc⟩
  obtain ⟨call,stable⟩ := transferReport e l
  let u := enterReport c.base t
  refine ⟨u,call.recorded (data:=none) rfl (.done _),
    ⟨⟨stable,h.frame,h.saved⟩,?_,?_,?_,?_,?_,?_,?_⟩,h.fresh⟩
  · exact read_put _ _ _
  · simp (disch := decide) only [u,enterReport_other,h.stack]
  · unfold u enterReport
    rw [read_put_other _ _ _ _ (by decide),read_put,linkReport]
  all_goals simp (disch := decide) only [u,enterReport_other,h.peers,h.column,h.transfer,h.list]

theorem filterLive (e : Boundary c p s) (h : Entered c p s t) (now : ¬expired c.a.q) :
    ∃ u v, Segment c.base c.caller t (intakeEvents c) u ∧ ScanRun c p (c.base+112) (intake c.a.q) u v ∧
      Filtered c p s v := by
  obtain ⟨u,entry,atU,data⟩ := beginIntake e h now
  obtain ⟨v,run,atV,_,away,count,contents⟩ :=
    invokeScan e atU (.inr rfl) (.inr rfl) data.peers data.header.1
  exact ⟨u,v,entry,run,by
    constructor
    · simpa only [goal,if_neg now] using atV
    · exact Pending.active e.geometry data now away count contents⟩

end Libp2p.FanoutMaintain.RISCV64
