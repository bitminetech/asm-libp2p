import Proofs.StreamAbortRISCV64Equal
import Proofs.QOpenedRISCV64Stages
noncomputable section
namespace Libp2p.QOpened.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)


theorem cancelEq (a : StreamAbort.RISCV64.Call) (p : Mapping) (eq : t.mem = u.mem) :
    (StreamAbort.RISCV64.result a p t).mem = (StreamAbort.RISCV64.result a p u).mem := by
  have patch {m n : Machine} {x y : Word} (e : m.mem = n.mem) :
      (storeWord p m x y).mem = (storeWord p n x y).mem := storeEq e _ _ _
  have h : (StreamAbort.RISCV64.pending a p t).mem = (StreamAbort.RISCV64.pending a p u).mem := by
    unfold StreamAbort.RISCV64.pending StreamAbort.emit
    split
    · exact patch eq
    · exact patch (patch (patch (patch (patch eq))))
    · exact patch (patch (patch (patch (patch (patch eq)))))
  exact StreamReset.RISCV64.sameResult a.inner p _ (patch (patch (patch h)))

theorem cancelCall (e : Boundary c p s) (ok : decision c.q = .abort) {h : Machine} (f : Searched c p s h)
    (pre : Stable p s t) (args : cancelArgs c p h t) :
    ∃ v, Piece c p t v .cancel ∧ Live c p s v 42 ∧ v.regs.get? .x2 = some c.frame ∧
      v.mem = (StreamAbort.RISCV64.result c.cancel p (cancelMem c p h)).mem ∧ Delta p c.rest (spills c p s) v := by
  have en := e.cancelEntry ok h t f pre args
  obtain ⟨v,run,stable,pc,sp,_,mem⟩ := StreamAbort.RISCV64.equal.effects _ _ _ en
  obtain ⟨w,rw,foot,_⟩ := StreamAbort.RISCV64.equal.memorySafety _ _ _ en
  obtain ⟨_,_,_,det⟩ := StreamAbort.RISCV64.equal.termination _ _ _ en
  cases (det _ run).trans (det _ rw).symm
  have frame : Stable p t v := ⟨stable.registers,stable.tags,stable.effects,stable.cycles,stable.choices,stable.ordinary⟩
  have start : Delta p c.rest (spills c p s) t :=
    (packet e (lookupRest e f) 64 (by decide) (by decide) (by decide) 4).same args.2.2
  have delta : Delta p c.rest (spills c p s) v := by
    apply start.chain (Q:=c.cancel.owned) foot
    intro x hx
    exact .inr (e.cancelSpace _ hx)
  have out : v.mem = (StreamAbort.RISCV64.result c.cancel p t).mem := mem
  exact ⟨v,⟨en,run⟩,nextLive e (pre.trans frame) delta pc,sp,
    out.trans (cancelEq _ _ args.2.2),delta⟩

end Libp2p.QOpened.RISCV64
