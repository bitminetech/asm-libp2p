import Proofs.StreamMsProtoRISCV64Stack
noncomputable section
namespace Libp2p.StreamMsProto.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open StreamQueue (Bytes Clear)

theorem resultEq (c : StreamQueue.RISCV64.Call) (p : Mapping) (eq : t.mem = u.mem) :
    (StreamQueue.RISCV64.result c p t).mem = (StreamQueue.RISCV64.result c p u).mem := by
  have saved : (StreamQueue.RISCV64.saved c p t).mem = (StreamQueue.RISCV64.saved c p u).mem :=
    storeEq eq
  have spill : (StreamQueue.RISCV64.spill c p (StreamQueue.RISCV64.saved c p t)).mem =
      (StreamQueue.RISCV64.spill c p (StreamQueue.RISCV64.saved c p u)).mem :=
    storeEq (storeEq (storeEq saved))
  unfold StreamQueue.RISCV64.result
  split
  · exact saved
  rename_i nz
  unfold StreamQueue.reference
  rw [if_neg nz,if_neg nz]
  have heap := GSAlloc.RISCV64.sameWrites p c.state c.key spill (GSAlloc.reference c.q.heap)
  split
  · exact heap
  exact StreamQueue.RISCV64.emitEq _ _ _ (storeEq (storeEq (storeEq heap)))

def Resume (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some (c.base+92) ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some (status c.q) ∧ t.mem = (result c p s).mem ∧ Frame p c.owned s t ∧
  loadWord p t (c.frame+8) = c.caller

theorem queue (e : Boundary c p s) (f : Stable p s t) (ft : Frame p c.localBytes s t)
    (lr : loadWord p t (c.frame+8) = c.caller) (h : QueueArgs c p s t) :
    ∃ u, StreamQueue.RISCV64.Run c.queue t u ∧ Resume c p s u := by
  obtain ⟨u,run,⟨st,pc,val,sp,_,mem⟩,fu⟩ := StreamQueue.RISCV64.verified (e.enqueue t h)
  obtain ⟨_,_,stack,_,_,_,eq,_⟩ := h
  have frame : Frame p c.queue.owned t u := fu
  have stable : Stable p t u := ⟨st.registers,st.tags,st.effects,st.cycles,st.choices,st.ordinary⟩
  exact ⟨u,run,f.trans stable,pc,sp.trans stack,val,mem.trans (resultEq c.queue p eq),
    (ft.weaken (fun _ i => .inl i)).trans (frame.weaken (fun _ i => .inr i)),
    (frame.wordEq e.returnApart).trans lr⟩
end Libp2p.StreamMsProto.RISCV64
