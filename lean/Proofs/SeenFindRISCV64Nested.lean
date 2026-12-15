import Proofs.SeenFindRISCV64Memory
import Proofs.MplexHeaderRISCV64Boundary

noncomputable section
namespace Libp2p.SeenFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (address_offset region_contains_offset patchWord)
open MplexHeader.RISCV64 (mapped_equal)
open IdxFind (DataAt)
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem Stable.nested (h : Stable p s t) (v : IdxFind.RISCV64.Stable p t u) :
    Stable p s u := by
  apply h.trans
  refine ⟨fun r hr => v.registers r ?_,v.tags,v.effects,v.cycles,v.choices,v.memory⟩
  cases r <;> first | rfl | contradiction

theorem stagedData (e : Boundary c p s) (mem : t.mem = (spills c p s).mem) :
    DataAt (fun a => mappedBytes (p.view t) a 8) (fun a => mappedBytes (p.view t) a 4)
      (p.view t).byteAt c.node c.input c.q := by
  have maps : p.view t = p.view (spills c p s) := by simp only [Placement.view,mem]
  rw [maps]
  refine data_transport e.valid.index e.data
    (fun x => (p.view (spills c p s)).byteAt x ≠ (p.view s).byteAt x) ?_ ?_ ?_ ?_
  · rintro _ (⟨j,rfl⟩|⟨j,rfl⟩) bad
    · exact bad (spillsAway e e.frameState _ (region_contains_offset _ e.stateValid j.val j.isLt))
    · exact bad (spillsAway e e.frameInput _ (region_contains_offset _ e.argValid j.val j.isLt))
  · exact fun _ h => mapped_equal 8 (fun i hi => Classical.byContradiction (h _ ⟨⟨i,hi⟩,rfl⟩))
  · exact fun _ h => mapped_equal 4 (fun i hi => Classical.byContradiction (h _ ⟨⟨i,hi⟩,rfl⟩))
  · exact fun _ h => Classical.byContradiction h

structure Staged (c : Call) (p : Mapping) (s t : Machine) : Prop where
  run : Segment c.base c.caller s (before c) t
  stable : Stable p s t
  mem : t.mem = (spills c p s).mem
  pc : t.regs.get? .PC = some (leaf c.base)
  ptr : t.regs.get? .x10 = some c.node
  query : t.regs.get? .x11 = some c.input
  out : t.regs.get? .x12 = some c.output
  sp : t.regs.get? .x2 = some c.frameBase
  ra : t.regs.get? .x1 = some (c.base+12)

theorem nested (e : Boundary c p s) (h : Staged c p s t) :
    IdxFind.RISCV64.Boundary p t (leaf c.base) c.node c.input c.output (c.base+12) c.q := by
  have code := keepIdx e (spillsAway e e.frameIdx)
  have img : IdxFind.RISCV64.ImageMapped (p.view t) (leaf c.base) := by
    simpa only [Placement.view,h.mem] using code
  have aligned : c.frameBase.toNat % 16 = 0 := by
    have := e.stackAligned
    have := e.space
    simp [Call.frameBase,BitVec.toNat_sub]
    omega
  have even : (leaf c.base).toNat % 2 = 0 := by
    have := e.even
    have := e.lower
    simp [leaf,BitVec.toNat_sub]
    omega
  have out {a : Address} (mem : IdxFind.RISCV64.OutByte c.output a) : c.out.Contains a := by
    obtain ⟨i,hi,rfl⟩ := mem
    exact region_contains_offset _ e.outValid i hi
  refine ⟨e.valid.index,e.stateValid,e.outValid,e.outputAligned,h.out,e.stateAligned,
    e.idxValid,e.argValid,img,h.pc,h.ptr,h.query,h.ra,⟨_,h.sp,aligned⟩,even,
    IdxFind.RISCV64.evenOffset c.base 12 e.even (by decide),?_,e.inputAligned,
    stagedData e h.mem,fun v hv => e.multiplyProfile v (h.stable.nested hv),
    fun v hv => e.profile v (h.stable.nested hv),
    fun v hv a n w span => e.fetch v (h.stable.nested hv) a n w (.inr span),
    fun v hv a n read => e.read v (h.stable.nested hv) a n (.inl read),
    fun v hv a n read => e.readUnmasked v (h.stable.nested hv) a n (.inl read),
    fun v hv => e.dataProfile v (h.stable.nested hv),
    fun v hv => e.write v (h.stable.nested hv) _ (.inr rfl),
    e.contiguous _ (.inr rfl),?_,?_,?_,?_,?_,e.distinct⟩
  · intro site member hit
    have lim : site.offset + 4 ≤ 112 := (IdxFind.RISCV64.site_bounds member).1
    unfold leaf at hit
    have bad : BitVec.ofNat 64 site.offset = 124 := by bv_omega
    have nat := congrArg BitVec.toNat bad
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at nat
    change site.offset = 124 at nat
    omega
  · rintro _ ⟨i,hi,rfl⟩
    rw [e.contiguous _ (.inr rfl) i hi]
    exact e.ordinary _ (.inr rfl) i hi
  · exact fun a ha i hi => (e.outputIdx _ (out ha) _ (region_contains_offset _ e.idxValid i hi)).symm
  · exact fun a ha i hi => (e.outputInput _ (out ha) _ (region_contains_offset _ e.argValid i hi)).symm
  · exact fun a ha i hi => (e.outputState _ (out ha) _ (region_contains_offset _ e.stateValid i hi)).symm
  · intro a ha i hi
    apply Ne.symm
    apply e.outputText _ (out ha)
    change c.text.Contains (c.base + BitVec.ofNat 64 12 + BitVec.ofNat 64 i)
    rw [address_offset]
    exact region_contains_offset _ e.textValid _ (show 12 + i < 56 by omega)

end Libp2p.SeenFind.RISCV64
