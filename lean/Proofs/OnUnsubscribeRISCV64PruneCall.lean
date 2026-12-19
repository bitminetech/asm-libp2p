import Proofs.PruneToRISCV64Equal
import Proofs.OnUnsubscribeRISCV64Shield
import Proofs.OnUnsubscribeRISCV64Pruning
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

open MplexHeader.RISCV64 (execute_stack_adjust)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
variable {i j : Nat}

theorem pruneCall (e : Boundary c p s) (env : Environment c p s)
    (h : Pruning c p s t i j) (yes : active c.a.q i)
    (fit : j < c.a.q.peers) (member : joined (c.a.q.row j)) :
    ∃ u es, PruneRun c p j t u es ∧ PruneDone c p s u i j := by
  have row := e.geometry.rows i yes j fit member
  obtain ⟨peers,topics,count,matrix,previous⟩ := env.pruneFields i yes j fit member _ h.prior
  have data : PruneTo.Inputs (view p t).read64 c.a.state (c.frame+80) (c.a.q.row j).prune := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,previous⟩
    · rw [row.peer];exact h.rack.peer
    · rw [row.topic,BitVec.add_assoc];exact h.rack.which
    · rw [row.now,BitVec.add_assoc];exact h.rack.time
    · rw [row.start];exact peers
    · rw [row.offset];exact topics
    · rw [row.count];exact count
    · rw [row.matrix];exact matrix
    · rw [row.duration,BitVec.add_assoc];exact h.rack.duration
  obtain ⟨entry,inside⟩ := env.prune i yes j fit member t h.stable h.frame
    h.site h.prior row.prune data
  obtain ⟨u,run,st,pc,sp,_,_,post,foot,_⟩ := PruneTo.RISCV64.verified entry
  have outside (x : Word) (no : ¬(c.nested x ∨ c.a.writes x)) :
      u.mem[x.toNat]? = t.mem[x.toNat]? := by
    apply foot
    intro y hy eq
    rw [e.flat] at eq
    subst y
    exact no (inside x hy)
  have unchanged : Beyond c (view p t) (view p u) := by
    intro x no
    exact asByte e (outside x no)
  have sub (x : Word) (no : ¬ c.owned x) : ¬(c.nested x ∨ c.a.writes x) :=
    fun hx => no (hx.imp_left nestedStack)
  have prior : afterPrune c p s i j (project c.a (view p u)) := by
    refine ⟨t,h.prior,h.site,data,?_⟩
    exact congrArg (project c.a) (viewEq (p:=p) post).symm
  have frame : Same c p s u := by
    intro x ord no
    exact Eq.trans (outside x (sub x no)) (h.frame x ord no)
  have stable : Stable p t u := by
    refine ⟨fun r hv _ _ => st.registers r hv,st.tags,st.effects,st.cycles,st.choices,st.ordinary,?_⟩
    rw [st.registers .fcsr rfl,st.registers .mstatus rfl]
    exact .same _ _
  exact ⟨u,_,⟨entry,h.site,run,rfl⟩,
    ⟨⟨⟨chainStable h.stable stable,frame,h.saved.keep e unchanged⟩,pc,sp⟩,h.rack.keep e unchanged,prior⟩⟩

end Libp2p.OnUnsubscribe.RISCV64
