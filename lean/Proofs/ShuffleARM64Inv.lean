import Proofs.ShuffleARM64Go

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : State}

theorem kept.trans (h : kept s t) (k : kept t v) : kept s v :=
  ⟨k.1.trans h.1,fun i  => (k.2 i ).trans (h.2 i )⟩

structure Inv (b : Word) (d r f : Relocation) (s : State)  (t : State)  : Prop where
  stable : Delta (buffers b d r f s).Writes s.mem t.mem
  sp : t.sp = (buffers b d r f s).sp
  nv : kept s t
  slots : Slots (buffers b d r f s) t.mem
  link : t.mem.read64 ((buffers b d r f s).sp + 40) = s.readReg64 .lr
  fp : t.mem.read64 ((buffers b d r f s).sp + 32) = s.readReg64 .x29
  live : t.status = .Running

theorem Entry.text (e : Entry b d r f s) (dlt : Delta (buffers b d r f s).Writes s.mem t.mem) :
    loaded b d t.mem := by
  exact preserveText _ _ _ _ e.code (dlt.outer e.valid)

theorem Entry.align (e : Entry b d r f s) (h : t.sp = (buffers b d r f s).sp) : t.spAligned = true := by
  apply (RandomBlock.ARM64.sp_alignment t).mpr
  rw [h]
  change (s.sp-48).toNat % 16 = 0
  have := e.available
  have := e.aligned
  rw [BitVec.toNat_sub,show (48 : Word).toNat = 48 from rfl]
  omega

theorem Inv.tested (e : Entry b d r f s) (h : Inv b d r f s t)
    (atPC : t.pc = b+32) :
    ∃ v, Segment b d (buffers b d r f s).fixed 8 t 10 v ∧
      Inv b d r f s v ∧ v.mem = t.mem ∧ v.readReg64 .x4 = t.readReg64 .x4 ∧
      v.pc = b+(if (t.readReg64 .x4).toNat ≤ 1 then 96 else 40) := by
  obtain ⟨v,run,live,ip,mem,stack,rem,keep⟩ := test (q := (buffers b d r f s)) atPC
    h.live (e.text (t := t) h.stable)
  refine ⟨v,run,⟨?_,stack.trans h.sp,h.nv.trans keep,?_,?_,?_,live⟩,mem,rem,ip⟩
  · rw [mem];exact h.stable
  · rw [mem];exact h.slots
  · rw [mem];exact h.link
  · rw [mem];exact h.fp

end Libp2p.Shuffle.ARM64
