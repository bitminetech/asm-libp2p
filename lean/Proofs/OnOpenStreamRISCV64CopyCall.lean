import Proofs.CopyRISCV64Equal
import Proofs.OnOpenStreamRISCV64Slots
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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


variable {h m : Machine}

theorem destination (e : Boundary c p s) (sel : selected c.q) {x : Word}
    (hx : (⟨c.dst,bytes c.q⟩ : Region).Contains x) : c.stateMem.Contains x := by
  have limit : (allocation c.q).toNat + bytes c.q ≤ c.q.extent := by
    obtain ⟨size,tgt,_,list,n⟩ := e.valid.app sel
    rcases (e.valid.stream sel).target with g|app
    · have := g.1.symm.trans tgt
      contradiction
    · have limit := app.2.2.2
      rw [size,list,n,countWord e.valid] at limit
      simpa only [bytes,Nat.mul_comm] using limit
  have n : 0 < bytes c.q := by have := e.valid.count; unfold bytes; omega
  have h : c.state.toNat + c.q.extent ≤ 2^64 := e.stateValid
  change c.dst.toNat ≤ x.toNat ∧ x.toNat < c.dst.toNat+bytes c.q at hx
  rw [Call.dst, BitVec.toNat_add,Nat.mod_eq_of_lt (by omega : c.state.toNat+(allocation c.q).toNat < 2^64)] at hx
  change c.state.toNat ≤ x.toNat ∧ x.toNat < c.state.toNat+c.q.extent
  omega

theorem copyChanges (e : Boundary c p s) (sel : selected c.q) (f : Copied c p h m) :
    Delta p c.stateMem.Contains (copyMem c p h) m := by
  intro a ha
  apply f.2
  rintro r hr ⟨x,g,eq⟩
  obtain rfl := List.mem_singleton.mp hr
  exact ha _ (destination e sel g) eq.symm

theorem copyKeep (e : Boundary c p s) (sel : selected c.q) (f : Copied c p h m)
    (k : Nat) (hk : k+8 ≤ 128) :
    loadWord p m (c.frame+word k) = loadWord p (copyMem c p h) (c.frame+word k) :=
  Delta.read e (copyChanges e sel f) (fun _ h => .inr (.inl h))
    (fun _ h => .inl (framePart e hk h))
    (fun _ a b => e.disjoint _ b (framePart e hk a))

theorem copyCall (e : Boundary c p s) (sel : selected c.q) (f : Searched c p s h)
    (d : Effects c p h) (prev : Delta p c.rest (spills c p s) (allocate c p h))
    (st : Stable p s t) (args : copyArgs c p h t) :
    ∃ u, Piece c p t u .copy ∧ Live c p s u 51 ∧ Copied c p h u ∧
      Delta p c.rest (spills c p s) u ∧ u.regs.get? .x2 = some c.frame := by
  have en := e.copyEntry sel h t f st args
  unfold CopyEntry at en
  have job := jobRead e d args.2.2
  obtain ⟨u,first,path,frame,_,output⟩ := Copy.RISCV64.invoke_reference en.boundary en.code en.pc
    en.argument en.source en.destination en.layout en.descriptor en.descriptorValid en.descriptorAligned
    en.sourceInput en.stateInput en.isolated en.link en.even en.outside
  have kept := frame.stable.1
  have stable : Stable p t u := ⟨fun r hr => kept.registers r (by cases r <;> first | rfl | contradiction),
    kept.tags,kept.effects,kept.cycles,kept.choices,frame.stable.2⟩
  have cm : Copied c p h u := by
    constructor
    · have same : Copy.RISCV64.memoryView p t = Copy.RISCV64.memoryView p (copyMem c p h) := by
        unfold Copy.RISCV64.memoryView Placement.view
        rw [args.2.2]
      rw [job,same] at output
      exact output
    · have bound := congrArg Copy.Job.stateExtent job
      change (Copy.RISCV64.readCopyJob p t c.jobPtr).stateExtent.toNat = bytes c.q at bound
      rw [bound] at frame
      intro a outside
      rw [frame.outside a (outside _ (.head _)),args.2.2]
  have rest := (copyRest e prev).chain (copyChanges e sel cm) (fun _ h => .inr (.inl h))
  exact ⟨u,⟨en,job,first,path.trace⟩,nextLive e (st.trans stable) rest first.returned,cm,rest,
    (kept.registers .x2 rfl).trans args.1.2.2.1⟩

end Libp2p.OnOpenStream.RISCV64
