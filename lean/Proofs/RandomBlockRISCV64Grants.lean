import Models.RandomBlockRISCV64Entry
import Proofs.RandomBlockGeometry
import Proofs.RandomBlockRISCV64Call

namespace Libp2p.RandomBlock.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort


variable {b : BitVec 64} {d : Relocation} {s t : CPU} {m : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

theorem Ready.prepared (r : Ready b d s t) :
    Prepared s.mem t (buffers b d s).drbg := by
  unfold Prepared
  rw [r.ptr]
  exact r.packed

theorem Ready.shaCells (r : Ready b d s t) (e : Entry b d s m) :
    Crypto.ARM64.Imported.CellsOnRange t.mem s.mem (sha b d) Crypto.RISCV64.image.size :=
  fun j hj => r.stable.frame _ (e.valid.outside e.valid.callee e.valid.stackSha j hj) (e.valid.away e.valid.callee e.valid.inputSha j hj)

theorem Ready.exec (r : Ready b d s t) (e : Entry b d s m) {n : Nat} (hn : n ≤ codeEnd + 2) :
    t.mem.canExec (sha b d) n = true := by
  have fit : codeEnd + 2 ≤ Crypto.RISCV64.image.size := by decide +kernel
  rw [Crypto.ARM64.Imported.canExec_cells_eq t.mem s.mem _ _
    (fun j hj => r.shaCells e j (by omega))]
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    fun j hj => (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp e.textExecute j (by omega)

theorem Ready.placement (r : Ready b d s t) (e : Entry b d s m) :
    CallerPlacement (sha b d) t 64 := by
  constructor
  · rw [r.ptr]
    have h := e.stackRAM.offset (k := 480) (size := 64) (by decide) (by decide)
    change RAMWindow ((buffers b d s).pack - 480 + 480) 64 at h
    rwa [BitVec.sub_add_cancel] at h
  · rw [r.dst]; exact e.dstRAM
  · unfold entryStack
    rw [r.sp]
    exact e.stackRAM.prefix (by decide : 480 ≤ 560)
  · exact e.imageRAM
  · exact r.exec e (Nat.le_refl _)

theorem Ready.grants (r : Ready b d s t) (e : Entry b d s m) :
    Grants (sha b d) t := by
  have g := e.valid
  have input : callerInput t 64 = (buffers b d s).temporary := by
    unfold callerInput
    rw [r.ptr]; rfl
  have dst : callerOutput t = (buffers b d s).state := by
    unfold callerOutput
    rw [r.dst]; rfl
  have stack : callerStack t = (buffers b d s).child := by
    unfold callerStack entryStack
    rw [r.sp]; rfl
  constructor
  · rw [r.ptr]
    have := g.packAligned
    omega
  · rw [r.dst]; exact g.dstAligned
  · rw [r.sp]; exact g.packAligned
  · rw [r.sp]; exact g.low
  · rw [r.link, BitVec.toNat_add, show (62 : Addr).toNat = 62 from rfl]
    have := e.wrapperAligned
    omega
  · rw [input]; exact g.temp
  · rw [dst]; exact g.dst
  · rw [stack]; exact g.below
  · exact g.callee
  · rw [dst,input]; exact reverse g.tempDst
  · rw [dst,stack]; exact reverse g.childDst
  · rw [dst]; exact g.dstSha
  · rw [stack,input]; exact g.belowTemp
  · rw [stack]; exact g.childSha
  · rw [input]
    exact fun a ha => r.stable.read _ _ (e.access.stackRead a (g.inTemp a ha))
  · rw [stack]
    exact fun a ha => r.stable.read _ _ (e.access.stackRead a (g.inChild a ha))
  · rw [stack]
    exact fun a ha => (r.stable.write _ _).trans (e.access.stackWrite a (g.inChild a ha))
  · rw [dst]
    exact fun a ha => (r.stable.write _ _).trans (e.access.dstWrite a ha)
  · exact r.pc
  · intro j hj
    have h := e.linked j hj
    unfold Arm64.Memory.read8 at *
    rw [r.shaCells e j hj]
    exact h
  · exact e.imageAligned
  · exact r.stable.read _ _ e.imageRead
  · exact r.exec e (by omega)
  · intro j hj
    have h := e.imageReadOnly j hj
    simp only [Arm64.Memory.perm, r.shaCells e j hj] at h ⊢
    exact h

end Libp2p.RandomBlock.RISCV64
