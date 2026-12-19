import Proofs.GossipPeerDownRISCV64Bounds
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




variable {cell topic count : Word} {row : Row} {plan : Plan}

open PromiseDropPeer (record capacity)

theorem publicDrop {q : Mapping} (e : Boundary c p s) (g : Boundary c q t) :
    PromiseDropPeer.RISCV64.fullTrace (c.forget p s) =
    PromiseDropPeer.RISCV64.fullTrace (c.forget q t) := by
  apply PromiseDropPeer.RISCV64.traceAgreement
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro i hi
  have eq := Option.some.inj ((e.inputs.promises i hi).symm.trans (g.inputs.promises i hi))
  change loadWord p s (record c.a.table i) = c.a.q.peer ↔ loadWord q t (record c.a.table i) = c.a.q.peer
  rw [eq]

theorem complete (e : Boundary c p s) (ok : Uniform c plan)
    (startRun : Segment c.base c.caller s (lead c) t)
    (h : Entered c p s t) (mem : t.mem = (spills c p s).mem) :
    ∃ u, Execution p c s (PromiseDropPeer.RISCV64.fullTrace (c.forget p s)) plan u ∧
      Value p c s u ∧ ABI c p s u ∧ Unchanged c p s u ∧
      NestedAll c plan c.a.cell c.a.topic c.a.q.rows ∧
      Bounded c (PromiseDropPeer.RISCV64.fullTrace (c.forget p s)) plan ∧
      ∀ ys other v, Execution p c s ys other v → v = u := by
  obtain ⟨a,forget,h1,sp,fp,delta,slots,post,pending⟩ := resume e h mem
  obtain ⟨u,scan,abi,z,stable,seen,flags,all,uniq⟩ :=
    loop e ok c.a.q.rows (.here _ _ _) h1 sp delta slots pending
  refine ⟨u,⟨t,a,startRun,forget,rfl,scan⟩,⟨z,?_,?_⟩,abi,stable,all,?_,?_⟩
  · exact seen.trans (visit_agrees .riscv64 (.here _ _ _) post)
  · rw [flags,fp]
  · apply totalBound _ all
    have hb := PromiseDropPeer.RISCV64.bound (c.forget p s)
    omega
  · rintro ys other v ⟨x,y,pre,dropRun,_,tail⟩
    have sx := segment_unique pre startRun rfl
    subst x
    have sy : y = a := PromiseDropPeer.RISCV64.Retires.unique (dropEntry e h mem) dropRun forget
    subst y
    exact uniq other v tail

end Libp2p.GossipPeerDown.RISCV64
