import Proofs.QConnOfRISCV64Equal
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


theorem resolveUnique {a : QConnOf.RISCV64.Call} (en : QConnOf.RISCV64.Entry a p s) (l : QConnOf.RISCV64.Run a s t) (r : QConnOf.RISCV64.Run a s u) : t = u := by
  obtain ⟨_,_,_,det⟩ := QConnOf.RISCV64.equal.termination _ _ _ en
  exact (det _ _ l).1.trans (det _ _ r).1.symm

theorem resolveCall (e : Boundary c p s) (ok : c.q.tag = 0) (pre : Stable p s t) (args : resolveArgs c p s t) :
    ∃ u, Piece c p t u .resolve ∧ Live c p s u 46 ∧ u.regs.get? .x2 = some c.frame ∧
      u.mem = (QConnOf.RISCV64.resultState c.resolve p (saved c p s)).mem ∧ Delta p c.rest (spills c p s) u := by
  have en := e.resolveEntry ok t pre args
  obtain ⟨v,run,pc,regs⟩ := QConnOf.RISCV64.equal.abi _ _ _ en
  obtain ⟨u,runu,tags,effects,cycles,choices⟩ := QConnOf.RISCV64.equal.effects _ _ _ en
  cases resolveUnique en run runu
  obtain ⟨w,runw,mem,ram,_,away⟩ := QConnOf.RISCV64.equal.memorySafety _ _ _ en
  cases resolveUnique en run runw
  have frame : Stable p t v :=
    ⟨fun r hr => regs r (by cases r <;> first | rfl | contradiction),tags,effects,cycles,choices,ram⟩
  have out : v.mem = (QConnOf.RISCV64.resultState c.resolve p (saved c p s)).mem :=
    mem.trans (storeEq args.2.2 (c.frame+72) (inbound c.q) p)
  have delta : Delta p c.rest (spills c p s) v :=
    (packet e (savedRest e) 72 (by decide) (by decide) (by decide) (inbound c.q)).same out
  exact ⟨v,⟨en,run⟩,nextLive e (pre.trans frame) delta pc,
    (regs .x2 rfl).trans args.1.2.2.1,out,delta⟩

end Libp2p.QOpened.RISCV64
