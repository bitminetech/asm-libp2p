import Proofs.QOpenedRISCV64Safety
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

local instance equalPlacement : Stream.RISCV64.Placement := streamPlacement
local instance equalResetPlacement : QReset.RISCV64.Placement := qResetPlacement

theorem row {a x : Machine} (v : Valid c.q) (h : Piece c p a x .lookup)
    (ok : Slot.low32 c.q.tag < Slot.countWord (Stream.slotTable c.q.streams)) :
    (Stream.RISCV64.leafCall c.lookup).header p a =
      c.q.headers (c.q.streams.start+(Slot.low32 c.q.tag).toNat*368) := by
  have lt : (Slot.low32 c.q.tag).toNat < c.q.streams.count := by
    have h := BitVec.lt_def.mp ok
    have small := v.streams.countLimit
    change (Slot.low32 c.q.tag).toNat < (word c.q.streams.count).toNat at h
    simp only [word,BitVec.toNat_ofNat] at h
    omega
  have ix : Slot.offsetWord (Stream.slotTable c.q.streams) c.q.tag =
      word (c.q.streams.start+(Slot.low32 c.q.tag).toNat*368) := by
    simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat]
    rfl
  have key : (Stream.RISCV64.leafCall c.lookup).handle p a = c.q.tag := h.2.1
  unfold Slot.RISCV64.Call.header
  rw [key]
  change loadWord p a (c.state+Slot.offsetWord (Stream.slotTable c.q.streams) c.q.tag) = _
  rw [ix]
  exact h.2.2.1 _ lt

theorem publicTrace : PublicTraceClaim := by
  intro c p s t e f
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_,StreamAbort.RISCV64.equal.publicTrace,QConnOf.RISCV64.equal.publicTrace,StreamNew.RISCV64.equal.publicTrace,QReset.RISCV64.equal.publicTrace,QStreamBind.RISCV64.equal.publicTrace⟩
  · intro a b l r h g
    have ka : (Stream.RISCV64.leafCall c.lookup).handle p a = c.q.tag := h.2.1
    have kb : (Stream.RISCV64.leafCall c.lookup).handle p b = c.q.tag := g.2.1
    have same := ka.trans kb.symm
    have headers : Slot.low32 ((Stream.RISCV64.leafCall c.lookup).handle p a) <
        Slot.countWord (Stream.RISCV64.leafCall c.lookup).table →
        (Stream.RISCV64.leafCall c.lookup).header p a = (Stream.RISCV64.leafCall c.lookup).header p b := by
      rw [ka]
      intro ok
      exact (row e.valid h ok).trans (row f.valid g ok).symm
    obtain ⟨_,_,_,_,trace⟩ := Stream.RISCV64.equal.publicTrace c.lookup p p a b h.1 g.1 same headers
    exact trace

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,⟨_,_,_,_,_,_,foot⟩,_⟩ := verified e
    exact ⟨t,run,foot,fun k hk => (safe e run k hk).1,Stream.RISCV64.equal,StreamAbort.RISCV64.equal,QConnOf.RISCV64.equal,StreamNew.RISCV64.equal,QReset.RISCV64.equal,QStreamBind.RISCV64.equal⟩
  have effects : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,⟨h,pc,sp,lr,_,m,_⟩,_⟩ := verified e
    exact ⟨t,run,h,pc,sp,lr,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,
    ⟨timing,Stream.RISCV64.equal.timing,StreamAbort.RISCV64.equal.timing,QConnOf.RISCV64.equal.timing,StreamNew.RISCV64.equal.timing,QReset.RISCV64.equal.timing,QStreamBind.RISCV64.equal.timing,publicTrace⟩,effects⟩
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

end Libp2p.QOpened.RISCV64
