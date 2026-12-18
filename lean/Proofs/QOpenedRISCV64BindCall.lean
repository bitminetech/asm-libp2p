import Proofs.QStreamBindRISCV64Equal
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


theorem bindUnique {a : QStreamBind.RISCV64.Call} (en : QStreamBind.RISCV64.Entry a p s) (l : QStreamBind.RISCV64.Run a s t) (r : QStreamBind.RISCV64.Run a s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := QStreamBind.RISCV64.equal.termination _ _ _ en
  exact (det _ _ l).1.trans (det _ _ r).1.symm

theorem bindEq (a : QStreamBind.RISCV64.Call) (p : Mapping) (eq : t.mem = u.mem) :
    (QStreamBind.RISCV64.resultState a p t).mem = (QStreamBind.RISCV64.resultState a p u).mem := by
  have m := storeEq eq a.handleAddress a.binding.handle p
  unfold QStreamBind.RISCV64.resultState
  split
  · unfold QStreamBind.RISCV64.patchU32
    generalize List.range 4 = xs
    have loop (r v : Machine) (h : r.mem = v.mem) :
        (xs.foldl (fun m i => VarintLength.RISCV64.patchByte m (p.physical a.mapAddress + word i)
          ((BitVec.ofNat 32 a.binding.index >>> (8 * i)).setWidth 8)) r).mem =
        (xs.foldl (fun m i => VarintLength.RISCV64.patchByte m (p.physical a.mapAddress + word i)
          ((BitVec.ofNat 32 a.binding.index >>> (8 * i)).setWidth 8)) v).mem := by
      induction xs generalizing r v with
      | nil => exact h
      | cons _ _ ih => apply ih; simp only [VarintLength.RISCV64.patchByte,h]
    exact loop _ _ m
  · exact m

theorem bindCall (e : Boundary c p s) (ok : binds c.q) {h : Machine} (init : Searched c p s h)
    (d : Delta p c.rest (spills c p s) (pending c p h))
    (pre : Stable p s t) (args : bindArgs c p h t) :
    ∃ u, Piece c p t u .bind ∧ Live c p s u 76 ∧ u.regs.get? .x2 = some c.frame ∧
      u.mem = (QStreamBind.RISCV64.resultState c.bind p (pending c p h)).mem ∧ Delta p c.rest (spills c p s) u := by
  have en := e.bindEntry ok h t init pre args
  obtain ⟨v,run,pc,regs⟩ := QStreamBind.RISCV64.equal.abi _ _ _ en
  obtain ⟨u,runu,tags,effects,cycles,choices⟩ := QStreamBind.RISCV64.equal.effects _ _ _ en
  cases bindUnique en run runu
  obtain ⟨w,runw,ram,away,_⟩ := QStreamBind.RISCV64.equal.memorySafety _ _ _ en
  cases bindUnique en run runw
  obtain ⟨y,runy,mem,_⟩ := QStreamBind.RISCV64.equal.reference _ _ _ en
  cases bindUnique en run runy
  have frame : Stable p t v :=
    ⟨fun r hr => regs r (by cases r <;> first | rfl | contradiction),tags,effects,cycles,choices,ram⟩
  have out : v.mem = (QStreamBind.RISCV64.resultState c.bind p (pending c p h)).mem :=
    mem.trans (bindEq _ _ args.2)
  have delta : Delta p c.rest (spills c p s) v := by
    apply (d.same args.2).chain (Q:=c.edits) _ (fun _ a => .inr a)
    intro x hx
    apply away
    intro hit
    obtain ⟨a,h,eq⟩ := e.bindSpace _ hit
    exact hx a h eq
  exact ⟨v,⟨en,run⟩,nextLive e (pre.trans frame) delta pc,
    (regs .x2 rfl).trans args.1.2.2.1,out,delta⟩

end Libp2p.QOpened.RISCV64
