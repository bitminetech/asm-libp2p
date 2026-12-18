import Proofs.OnOpenStreamRISCV64Safety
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

theorem sameOpened {payload : List Byte} (len : c.q.stream.offer.bytes.length = payload.length) :
    opened (changeBytes c payload).q = opened c.q := by
  change StreamOpen.opened (StreamOpen.RISCV64.changeBytes c.attempt payload).q = StreamOpen.opened c.attempt.q
  simp only [StreamOpen.opened,StreamOpen.outcome,StreamOpen.RISCV64.offerStatus (c:=c.attempt) (bytes:=payload) len]
  rfl


local instance equalPlaced : Peer.RISCV64.Placement := peerPlacement

private theorem jobEq (a b : Copy.WordJob) (h : a.toJob = b.toJob) : a = b := by
  cases a; cases b
  simp only [Copy.WordJob.toJob,Copy.Job.mk.injEq,BitVec.toNat_inj] at h
  simp only [Copy.WordJob.mk.injEq]
  exact h


theorem row {a x : Machine} (v : Valid c.q) (h : Piece c p a x .lookup)
    (ok : Slot.low32 c.q.handle < Slot.countWord (Peer.slotTable c.q.peers)) :
    (Peer.RISCV64.leafCall c.lookup).header p a =
      c.q.headers (c.q.peers.start+(Slot.low32 c.q.handle).toNat*184) := by
  have lt : (Slot.low32 c.q.handle).toNat < c.q.peers.count := by
    have h := BitVec.lt_def.mp ok
    have small := v.peers.countLimit
    change (Slot.low32 c.q.handle).toNat < (word c.q.peers.count).toNat at h
    simp only [word,BitVec.toNat_ofNat] at h
    omega
  have ix : Slot.offsetWord (Peer.slotTable c.q.peers) c.q.handle =
      word (c.q.peers.start+(Slot.low32 c.q.handle).toNat*184) := by
    simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat]
    rfl
  have key : (Peer.RISCV64.leafCall c.lookup).handle p a = c.q.handle := h.2.1
  unfold Slot.RISCV64.Call.header
  rw [key]
  change loadWord p a (c.state+Slot.offsetWord (Peer.slotTable c.q.peers) c.q.handle) = _
  rw [ix]
  exact h.2.2.1 _ lt

theorem publicTrace : PublicTraceClaim := by
  intro c p s t bytes e f len
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  have eq : route c = route (changeBytes c bytes) := by
    simp only [route,heapRoute,streamRoute,sameOpened len]
    rfl
  refine ⟨x,y,left,right,eq,?_,rfl,?_,rfl,?_⟩
  · intro a b l r h g
    have ka : (Peer.RISCV64.leafCall c.lookup).handle p a = c.q.handle := h.2.1
    have kb : (Peer.RISCV64.leafCall c.lookup).handle p b = c.q.handle := g.2.1
    have same := ka.trans kb.symm
    have headers : Slot.low32 ((Peer.RISCV64.leafCall c.lookup).handle p a) <
        Slot.countWord (Peer.RISCV64.leafCall c.lookup).table →
        (Peer.RISCV64.leafCall c.lookup).header p a = (Peer.RISCV64.leafCall c.lookup).header p b := by
      rw [ka]
      intro ok
      exact (row e.valid h ok).trans (row f.valid g ok).symm
    obtain ⟨_,_,_,_,trace⟩ := Peer.RISCV64.equal.publicTrace c.lookup p p a b h.1 g.1 same headers
    exact trace
  · intro a b l r h g
    have same := jobEq (Copy.RISCV64.readCopyJob p a c.jobPtr) (Copy.RISCV64.readCopyJob p b c.jobPtr)
      (h.2.1.trans g.2.1.symm)
    dsimp only
    rw [same]
    exact ⟨rfl,rfl⟩
  · intro hit
    obtain ⟨a,_,h⟩ := pieceAt left hit
    obtain ⟨b,_,k⟩ := pieceAt right (k:=.attempt) (eq ▸ hit)
    obtain ⟨_,_,_,_,same⟩ := StreamOpen.RISCV64.equal.publicTrace c.attempt p a b bytes h.1 k.1 len
    exact same

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,_,_,foot⟩,_⟩ := verified e
    exact ⟨t,run,foot,fun k hk => (safe e run k hk).1,Peer.RISCV64.equal,HeapAlloc.RISCV64.equal,Copy.RISCV64.equal,
      StreamOpen.RISCV64.equal,ActionReserve.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨h,pc,sp,lr,_,m,_⟩,_⟩ := verified e
    exact ⟨t,run,h,pc,sp,lr,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨timing,Peer.RISCV64.equal.timing,HeapAlloc.RISCV64.equal.timing,Copy.RISCV64.equal.timing,
      StreamOpen.RISCV64.equal.timing,ActionReserve.RISCV64.equal.timing,publicTrace⟩,effects⟩
  · intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,code,m,_⟩,ok⟩ := verified e
    exact ⟨t,run,code,ok,m⟩
  · intro c p s e
    obtain ⟨t,run,⟨h,pc,sp,lr,_⟩,_⟩ := verified e
    exact ⟨t,run,h,pc,sp,lr⟩
  · intro c p s e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,routeLength c,fun k hk => (safe e run k hk).2,fun _ other => chainUnique other run⟩
  · intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,code,m,_⟩,_⟩ := verified e
    exact ⟨t,run,code,m⟩

end Libp2p.OnOpenStream.RISCV64
