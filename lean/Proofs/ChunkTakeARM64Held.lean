import Proofs.OnStreamCloseARM64Ready
import Proofs.ChunkTakeARM64Restore

namespace Libp2p.ChunkTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem keepSmall {i : BitVec 5} (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro h; subst j; omega


theorem spillFields (e : CallBoundary b s q) : Inputs (spills s).read64 (ptr s) (arg s) q := by
  have base := spilled s
  have state (x : Word) (h : Cell (ptr s) q x) :=
    base.read64 (a:=x) (fun i hi => e.disjoint _ (cellBytes h ⟨⟨i,hi⟩,rfl⟩))
  have front := chunkCell e.valid (ptr s) 0 (by decide) (by decide)
  rw [show word 0 = 0#64 from rfl, BitVec.add_zero] at front
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (base.read64 (fun i hi h => (e.separate _ (.inl h)).2.2.1 ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.heap.1
  · exact fun x hx => (state _ ⟨x.1,HeapFree.totalSlots e.valid.heap x hx,rfl⟩).trans (e.fields.heap.2 x hx)
  · exact (base.read64 (fun i hi h => e.unaliased _ (.inl h) ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.limit
  · exact (base.read64 (fun i hi h => (e.otherFields _ (.inl h)).1 ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.slot
  · exact (base.read64 (fun i hi h => (e.otherFields _ (.inl h)).2 ⟨⟨i,hi⟩,rfl⟩)).trans e.fields.shift
  · exact (state _ (streamCell e.valid _ 88 (by decide) (by decide))).trans e.fields.head
  · exact (state _ (streamCell e.valid _ 104 (by decide) (by decide))).trans e.fields.queued
  · exact (state _ front).trans e.fields.next
  · exact (state _ (chunkCell e.valid _ 8 (by decide) (by decide))).trans e.fields.length
  · exact (state _ (chunkCell e.valid _ 16 (by decide) (by decide))).trans e.fields.sent

def Held (s t : State) (q : Request) (pc a d n : Word) :=
  t.pc = pc ∧ t.status = .Running ∧ t.sp = frame s ∧ ambient t = ambient {s with sp := frame s} ∧
    Kept s t ∧ ptr t = ptr s ∧ arg t = arg s ∧
    t.readReg64 .x4 = chunk (ptr s) q ∧ t.readReg64 .x5 = q.length ∧
    t.readReg64 .x6 = q.sent ∧ t.readReg64 .x7 = count q ∧
    t.readReg64 .x3 = a ∧ t.readReg64 .x2 = d ∧ t.readReg64 .x8 = n

end Libp2p.ChunkTake.ARM64
