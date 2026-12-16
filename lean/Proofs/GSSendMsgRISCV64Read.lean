import Proofs.GSSendMsgSpan
import Proofs.GSSendMsgRISCV64Check
noncomputable section
namespace Libp2p.GSSendMsg.RISCV64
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



theorem targetOwned (e : Boundary c p s) (nz : place c.q ≠ 0) (x : Word) (h : c.payload x) :
    c.owned x := .inl (payloadPart e nz h)

theorem readCount (e : Boundary c p s) (nz : place c.q ≠ 0) (d : Delta p c.payload (allocated c p s) t) :
    loadWord p t (topicSlot c.state c.q+16) = count c.q := by
  refine (Delta.read e d (targetOwned e nz) ?_ (fun _ h => untouchedLen e.valid nz h)).trans (e.afterReserve nz).1
  intro x h
  rw [topicLoc] at h
  exact .inl (heapPart e (topicSlotWord e) h)

theorem sourceOwned (e : Boundary c p s) {i : Nat} (hi : i < c.q.name.length) :
    c.owned (source c.state c.q + word i) := by
  have := e.valid.limit
  have := e.valid.topic
  have bound : c.q.topic.toNat+32 + i < c.q.heap.extent := by unfold GSAlloc.Request.extent; omega
  apply Or.inl
  simpa [source,topicSlot,address,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using
    region_contains_offset _ e.heapValid _ bound

theorem readName (e : Boundary c p s) (nz : place c.q ≠ 0) (d : Delta p c.payload (allocated c p s) t) :
    Name (p.view t).byteAt c.state c.q := by
  intro i hi
  refine (d.view ?_).trans ((e.afterReserve nz).2.1 i hi)
  intro x hx eq
  exact untouchedName (p:=c.state) e.valid nz hi ((e.injective _ _ (sourceOwned e hi)
    (targetOwned e nz x hx) eq).symm ▸ hx)

theorem dataOwned (e : Boundary c p s) {i : Nat} (hi : i < c.q.content.length) :
    c.owned (dataPtr c.state c.q + word i) := by
  have span := e.valid.sourceSpan
  have bound : c.q.dataOff.toNat + i < c.q.heap.extent := by omega
  apply Or.inl
  simpa [dataPtr,address,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using
    region_contains_offset _ e.heapValid _ bound

theorem readData (e : Boundary c p s) (nz : place c.q ≠ 0) (d : Delta p c.payload (allocated c p s) t) :
    Content (p.view t).byteAt c.state c.q := by
  intro i hi
  refine (d.view ?_).trans ((e.afterReserve nz).2.2 i hi)
  intro x hx eq
  exact untouchedData (p:=c.state) e.valid nz hi ((e.injective _ _ (dataOwned e hi)
    (targetOwned e nz x hx) eq).symm ▸ hx)

theorem readTopic (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (d : Delta p c.payload (allocated c p s) t) :
    loadWord p t (c.input+48) = c.q.topic := by
  have arg (x : Word) (h : SeenFind.AtByte (c.input+48) 8 x) := argPart e (i:=48) (by decide) h
  have own (x : Word) (h : SeenFind.AtByte (c.input+48) 8 x) : c.owned x := .inr (.inr (arg x h))
  refine (Delta.read e d (targetOwned e nz) own
    (fun x h w => e.distinct x (.inl (payloadPart e nz w)) (arg x h))).trans ?_
  exact (carry e z.delta (fun _ w => .inr (.inl w)) own
    (fun x h w => e.topicSeparate x w h)).trans (savedTopic e)

theorem readStart (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (d : Delta p c.payload (allocated c p s) t) :
    loadWord p t (c.input+64) = c.q.dataOff := by
  have arg (x : Word) (h : SeenFind.AtByte (c.input+64) 8 x) := argPart e (i:=64) (by decide) h
  have own (x : Word) (h : SeenFind.AtByte (c.input+64) 8 x) : c.owned x := .inr (.inr (arg x h))
  refine (Delta.read e d (targetOwned e nz) own
    (fun x h w => e.distinct x (.inl (payloadPart e nz w)) (arg x h))).trans ?_
  exact (carry e z.delta (fun _ w => .inr (.inl w)) own
    (fun x h w => e.dataSeparate x w h)).trans (savedData e)

theorem readLength (e : Boundary c p s) (z : Reserved c p s) (nz : place c.q ≠ 0)
    (d : Delta p c.payload (allocated c p s) t) :
    loadWord p t (c.input+56) = inner c.q := by
  have arg (x : Word) (h : SeenFind.AtByte (c.input+56) 8 x) := argPart e (i:=56) (by decide) h
  have own (x : Word) (h : SeenFind.AtByte (c.input+56) 8 x) : c.owned x := .inr (.inr (arg x h))
  refine (Delta.read e d (targetOwned e nz) own
    (fun x h w => e.distinct x (.inl (payloadPart e nz w)) (arg x h))).trans ?_
  exact (carry e z.delta (fun _ w => .inr (.inl w)) own
    (fun x h w => e.innerSeparate x w h)).trans (savedLength e)


end Libp2p.GSSendMsg.RISCV64
