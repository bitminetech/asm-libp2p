import Proofs.StreamOpenRISCV64Safety
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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


variable {bytes : List Byte}

theorem offerStatus (len : c.q.offer.bytes.length = bytes.length) :
    StreamPropose.status (changeBytes c bytes).q.offer = StreamPropose.status c.q.offer := by
  simp [StreamPropose.status, changeBytes, StreamPropose.Request.gossip, StreamPropose.Request.app,
    StreamMsProto.status, StreamMsProto.Request.queue, StreamMsProto.Request.frame,
    StreamMsProto.Request.slice, MsProtoPut.reference, MsProtoPut.Request.length,
    MsProtoPut.Request.count, StreamQueue.status, StreamQueue.Request.count, StreamQueue.Request.offset,
    StreamPropose.Request.entry, StreamPropose.Request.message, StreamPropose.Request.version, len]


theorem sameRoute (len : c.q.offer.bytes.length = bytes.length) :
    route (changeBytes c bytes) = route c := by
  simp only [route,selectedRoute,proposalRoute,cleanupRoute,offerStatus len]
  rfl

theorem publicTrace : PublicTraceClaim := by
  intro c p s t bytes e f len
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  have eq := sameRoute len
  refine ⟨x,y,left,right,eq.symm,rfl,rfl,rfl,?_,rfl,rfl⟩
  intro hit
  obtain ⟨a,_,h⟩ := pieceAt left hit
  obtain ⟨b,_,k⟩ := pieceAt right (show Block.offer ∈ route (changeBytes c bytes) by rw [eq]; exact hit)
  obtain ⟨_,_,_,_,same⟩ := StreamPropose.RISCV64.equal.publicTrace c.offer p a b bytes h.1 k.1 len
  exact same

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,_,_,foot⟩,_⟩ := verified e
    exact ⟨t,run,foot,safe e run,StreamNew.RISCV64.equal,StreamMsOut.RISCV64.equal,
      StreamPropose.RISCV64.equal,StreamFree.RISCV64.equal,HeapFree.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨h,pc,sp,lr,_,m,_⟩,_⟩ := verified e
    exact ⟨t,run,h,pc,sp,lr,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨timing,StreamNew.RISCV64.equal.timing,StreamMsOut.RISCV64.equal.timing,
      StreamPropose.RISCV64.equal.timing,StreamFree.RISCV64.equal.timing,
      HeapFree.RISCV64.equal.timing,publicTrace⟩,effects⟩
  · intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,code,m,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,ok,m⟩
  · intro c p s e
    obtain ⟨t,run,⟨h,pc,sp,lr,_⟩,_⟩ := verified e
    exact ⟨t,run,h,pc,sp,lr⟩
  · intro c p s e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,boundChain run,fun _ other => chainUnique other run⟩
  · intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,code,m,_⟩,_⟩ := verified e
    exact ⟨t,run,code,m⟩

end Libp2p.StreamOpen.RISCV64
