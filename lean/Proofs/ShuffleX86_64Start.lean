import Proofs.ShuffleX86_64Begin
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem startLoop (e : Entry b d r f s) :
    ∃ v, Segment b d (buffers b d r f s).fixed 0 s 6 v ∧
      Inv b d r f s v ∧ v.rip = b+25 ∧
      v.regs.rcx = word (buffers b d r f s).count ∧ Delta (buffers b d r f s).Scratch (byteView s.mem) (byteView v.mem) := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  obtain ⟨t,entry,ip,live,stack,ptr,arg,drbg,pre,nv,ret⟩ := reserve e
  have first : (byteView t.mem).read64 q.rangePtr = word q.first := by
    have h := pre.args g 0 (by decide)
    rw [show q.rangePtr+word 0 = q.rangePtr by simp [word]] at h
    rw [h]
    change _ = word ((byteView s.mem).read64 q.rangePtr).toNat
    simp [word,q]
  have count : (byteView t.mem).read64 (q.rangePtr+8#64) = word q.count := by
    refine (pre.args g 8 (by decide)).trans ?_
    change _ = word ((byteView s.mem).read64 (q.rangePtr+8)).toNat
    simp [word,q]
  obtain ⟨v,init,run,pc,wm,sp,rem,keep⟩ :=
    initializeStack (q := q) ip live
      (e.text (t := t) pre.scratch) g
      (fun v h => e.text (t := v) (pre.scratch.trans h.scratch)) stack ptr arg drbg first count
  have full := entry.append init
  have dlt : Delta q.Scratch (byteView s.mem) (byteView v.mem) := by rw [wm]; exact pre.trans (setup_delta g _)
  refine ⟨v,full,⟨dlt.scratch,sp,nv.trans keep,?_,?_,run⟩,
    pc,rem,dlt⟩
  · rw [wm]; exact setup_slots _ _
  · rw [wm]; exact (setup_keep q _ 5 (by decide) (by decide)).trans ret

end Libp2p.Shuffle.X86_64
