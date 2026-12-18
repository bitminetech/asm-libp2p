import Proofs.QResetRISCV64Equal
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


local instance placedQueue : QReset.RISCV64.Placement := qResetPlacement

theorem rejectUnique {a : QReset.RISCV64.Call} (en : QReset.RISCV64.Entry a p s) (l : QReset.RISCV64.Run a s t) (r : QReset.RISCV64.Run a s u) : t = u := by
  obtain ⟨_,_,_,_,det⟩ := QReset.RISCV64.equal.termination _ _ _ en
  exact (det _ l).trans (det _ r).symm

theorem rejectEq (a : QReset.RISCV64.Call) (p : Mapping) (eq : t.mem = u.mem) :
    (QReset.RISCV64.result a p t).mem = (QReset.RISCV64.result a p u).mem := by
  have patch {m n : Machine} {x y : Word} (e : m.mem = n.mem) :
      (patchWord m x y).mem = (patchWord n x y).mem :=
    VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ e
  have init : (QReset.RISCV64.stackWrites a p t).mem = (QReset.RISCV64.stackWrites a p u).mem :=
    patch (patch (patch (patch (patch eq))))
  unfold QReset.RISCV64.result
  split
  · exact init
  · exact patch (patch (patch (patch (patch (patch init)))))

theorem rejectCall (e : Boundary c p s) (ok : rejects c.q) {h : Machine} (init : Searched c p s h)
    (d : Delta p c.rest (spills c p s) (pending c p h))
    (pre : Stable p s t) (args : rejectArgs c p h t) :
    ∃ u, Piece c p t u .reject ∧ Live c p s u 72 ∧ u.regs.get? .x2 = some c.frame ∧
      u.mem = (QReset.RISCV64.result c.reject p (pending c p h)).mem ∧ Delta p c.rest (spills c p s) u := by
  have en := e.rejectEntry ok h t init pre args
  obtain ⟨v,run,pc,sp,_,regs⟩ := QReset.RISCV64.equal.abi _ _ _ en
  obtain ⟨u,runu,effects,tags,cycles,choices⟩ := QReset.RISCV64.equal.effects _ _ _ en
  cases rejectUnique en run runu
  obtain ⟨w,runw,mem,ram,_,away⟩ := QReset.RISCV64.equal.memorySafety _ _ _ en
  cases rejectUnique en run runw
  have frame : Stable p t v :=
    ⟨fun r hr => regs r (by cases r <;> first | rfl | contradiction),tags,effects,cycles,choices,ram⟩
  have out : v.mem = (QReset.RISCV64.result c.reject p (pending c p h)).mem :=
    mem.trans (rejectEq _ _ args.2)
  have delta : Delta p c.rest (spills c p s) v := by
    apply (d.same args.2).chain (Q:=c.edits) _ (fun _ a => .inr a)
    intro x hx
    apply away
    intro hit
    obtain ⟨a,h,eq⟩ := e.rejectSpace _ hit
    exact hx a h eq
  exact ⟨v,⟨en,run⟩,nextLive e (pre.trans frame) delta pc,
    sp,out,delta⟩

end Libp2p.QOpened.RISCV64
