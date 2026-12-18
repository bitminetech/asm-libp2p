import Proofs.GossipPeerUpRISCV64Safety
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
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



theorem sameOpened {payload : List Byte} (len : c.q.stream.offer.bytes.length = payload.length) :
    opened (changeBytes c payload).q = opened c.q := by
  change StreamOpen.opened (StreamOpen.RISCV64.changeBytes c.attempt payload).q = StreamOpen.opened c.attempt.q
  simp only [StreamOpen.opened,StreamOpen.outcome,StreamOpen.RISCV64.offerStatus (c:=c.attempt) (bytes:=payload) len]
  rfl

theorem publicTrace : PublicTraceClaim := by
  intro c p s t bytes e f len
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  have eq : route c = route (changeBytes c bytes) := by
    unfold route
    rw [sameOpened len]
    rfl
  obtain ⟨a,_,h⟩ := pieceAt left (k:=.attempt) (by simp [route])
  obtain ⟨b,_,k⟩ := pieceAt right (k:=.attempt) (by simp [route])
  obtain ⟨_,_,_,_,same⟩ := StreamOpen.RISCV64.equal.publicTrace c.attempt p a b bytes h.1 k.1 len
  exact ⟨x,y,left,right,eq,rfl,rfl,rfl,rfl,same⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,_,_,foot⟩,_⟩ := verified e
    exact ⟨t,run,foot,safe e run,DwRing.RISCV64.equal,Zero.RISCV64.equal,
      StreamOpen.RISCV64.equal,StreamIndex.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨h,pc,sp,lr,_,m,_⟩,_⟩ := verified e
    exact ⟨t,run,h,pc,sp,lr,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨timing,DwRing.RISCV64.equal.timing,Zero.RISCV64.equal.timing,
      StreamOpen.RISCV64.equal.timing,StreamIndex.RISCV64.equal.timing,publicTrace⟩,effects⟩
  · intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,code,m,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,ok,m⟩
  · intro c p s e
    obtain ⟨t,run,⟨h,pc,sp,lr,_⟩,_⟩ := verified e
    exact ⟨t,run,h,pc,sp,lr⟩
  · intro c p s e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,boundChain e run,fun _ other => chainUnique other run⟩
  · intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,code,m,_⟩,_⟩ := verified e
    exact ⟨t,run,code,m⟩

end Libp2p.GossipPeerUp.RISCV64
