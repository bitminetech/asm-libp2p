import Proofs.ChunkTakeRISCV64Delta
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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



theorem updatedDelta (e : Boundary c p s) : Delta p (revised c) s (updated c p s) := by
  have h0 := (copiedDelta e).widen (Q:=revised c) (fun _ h => .inl h)
  have h1 := Delta.word e h0 (a:=c.slot) (.inr (.inl rfl)) (fun _ hi => .inr (.inr (slotByte e hi))) (count c.q)
  have h2 := Delta.word e h1 (.inr (.inr (chunkCell e.valid _ 16 (by decide) (by decide))))
    (fun i hi => .inr (.inl (.inl ⟨⟨i,hi⟩,rfl⟩))) (c.q.sent+count c.q)
  exact Delta.word e h2 (.inr (.inr (streamCell e.valid _ 104 (by decide) (by decide))))
    (fun i hi => .inr (.inl (.inr (.inl ⟨⟨i,hi⟩,rfl⟩)))) (c.q.queued-count c.q)

theorem savedDelta (e : Boundary c p s) : Delta p (revised c) s (saved c p s) := by
  have h := Delta.word e (updatedDelta e) (.inr (.inr (streamCell e.valid _ 88 (by decide) (by decide))))
    (fun i hi => .inr (.inl (.inr (.inr (.inl ⟨⟨i,hi⟩,rfl⟩))))) c.q.next
  unfold saved detach
  split
  · exact Delta.word e h (.inr (.inr (streamCell e.valid _ 96 (by decide) (by decide))))
      (fun i hi => .inr (.inl (.inr (.inr (.inr ⟨⟨i,hi⟩,rfl⟩))))) c.q.next
  · exact h

theorem outside (e : Boundary c p s) : Footprint c p s (saved c p s) :=
  (savedDelta e).widen (within e)

theorem readIntact (e : Boundary c p s) (h : Delta p (revised c) s t)
    {x : Word} (cell : Cell c.state c.q x) (ok : ∀ a, SeenFind.AtByte x 8 a → ¬Edited c.state c.q a) :
    loadWord p t x = loadWord p s x := by
  obtain ⟨j,hj,rfl⟩ := cell
  apply mapped_equal
  intro i hi
  have hs := heapByte e hj hi
  refine h.view fun a ha eq => ?_
  have same := e.injective _ _ (.inl hs) (within e _ ha) eq
  subst a
  rcases ha with (st|out)|edit|r
  · exact e.disjoint _ hs st
  · exact (e.outputApart _ out).1 hs
  · exact ok _ ⟨⟨i,hi⟩,rfl⟩ edit
  exact e.distinct _ (.inl hs) r

theorem savedInputs (e : Boundary c p s) :
    HeapFree.Inputs (loadWord p (saved c p s)) c.state c.input c.q.heap := by
  constructor
  · exact (requestWord e (outside e) (.inl rfl)).trans e.inputs.heap.1
  intro x hx
  have sz := HeapFree.totalSlots e.valid.heap x hx
  obtain ⟨ne,lo⟩ := e.valid.metadata x hx
  exact (readIntact e (savedDelta e) ⟨_,sz,rfl⟩ (fun _ h => protectedSlot e.valid sz lo ne h)).trans
    (e.inputs.heap.2 x hx)

theorem nextWord (e : Boundary c p s) : loadWord p (updated c p s) (chunk c.state c.q) = c.q.next := by
  have n := chunkCell e.valid c.state 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at n
  exact (readIntact e (updatedDelta e) n (fun _ h => nextProtected e.valid h)).trans e.inputs.next

theorem copiedLink (e : Boundary c p s) : loadWord p (copied c p s) c.frame = c.caller := by
  refine Eq.trans ?_ (spilledLink e)
  have h : Delta p c.payload (spills c p s) (copied c p s) :=
    copyDelta (Delta.refl _ _ _) _ _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  apply mapped_equal
  intro i hi
  have f := frameByte e hi
  refine h.view fun a ha eq => ?_
  have same := e.injective _ _ (.inr (.inl f)) (.inr (.inr (.inr ha))) eq
  exact (e.outputApart _ ha).2.1 (same ▸ f)

theorem updatedLink (e : Boundary c p s) : loadWord p (updated c p s) c.frame = c.caller := by
  simp only [updated,advance]
  have h0 := preserveLink (t:=copied c p s) (a:=c.input+8) (v:=count c.q) e (.inl rfl) (copiedLink e)
  have h1 := preserveLink e (a:=chunk c.state c.q+16) (v:=c.q.sent+count c.q)
    (.inr (chunkCell e.valid _ 16 (by decide) (by decide))) h0
  have h2 := preserveLink e (a:=stream c.state c.q+104) (v:=c.q.queued-count c.q)
    (.inr (streamCell e.valid _ 104 (by decide) (by decide))) h1
  exact h2

theorem savedLink (e : Boundary c p s) : loadWord p (saved c p s) c.frame = c.caller := by
  unfold saved detach
  have h := preserveLink e (t:=updated c p s) (a:=stream c.state c.q+88) (v:=c.q.next) (.inr (streamCell e.valid _ 88 (by decide) (by decide))) (updatedLink e)
  split
  · exact preserveLink e (a:=stream c.state c.q+96) (v:=c.q.next) (.inr (streamCell e.valid _ 96 (by decide) (by decide))) h
  · exact h

end Libp2p.ChunkTake.RISCV64
