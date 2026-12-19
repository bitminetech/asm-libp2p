import Proofs.ShuffleARM64Begin

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : State}

theorem startLoop (e : Entry b d r f s) :
    ∃ v, Segment b d (buffers b d r f s).fixed 0 s 8 v ∧
      Inv b d r f s v ∧ v.pc = b+32 ∧
      v.readReg64 .x4 = word (buffers b d r f s).count ∧ Delta (buffers b d r f s).Scratch s.mem v.mem := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  obtain ⟨t,entry,ip,live,stack,ptr,arg,drbg,pre,nv,ret,fp⟩ := reserve e
  have first : t.mem.read64 q.rangePtr = word q.first := by
    have h := pre.args g 0 (by decide)
    rw [show q.rangePtr+word 0 = q.rangePtr by simp [word]] at h
    rw [h]
    change _ = word (s.mem.read64 q.rangePtr).toNat
    simp [word,q]
  have count : t.mem.read64 (q.rangePtr+8#64) = word q.count := by
    refine (pre.args g 8 (by decide)).trans ?_
    change _ = word (s.mem.read64 (q.rangePtr+8)).toNat
    simp [word,q]
  obtain ⟨v,init,run,pc,wm,sp,rem,keep⟩ :=
    initializeStack (q := q) ip live
      (e.text (t := t) pre.scratch) g (pre.pass e.access) (e.align stack)
      (fun v h => e.text (t := v) (pre.scratch.trans h.scratch)) stack ptr arg drbg first count
  have full := entry.append init
  have dlt : Delta q.Scratch s.mem v.mem := by rw [wm]; exact pre.trans (setup_delta g _)
  refine ⟨v,full,⟨dlt.scratch,sp,nv.trans keep,?_,?_,?_,run⟩,
    pc,rem,dlt⟩
  · rw [wm]; exact setup_slots _ _
  · rw [wm]; exact (setup_keep q _ 5 (by decide) (by decide)).trans ret
  · rw [wm]; exact (setup_keep q _ 4 (by decide) (by decide)).trans fp

end Libp2p.Shuffle.ARM64
