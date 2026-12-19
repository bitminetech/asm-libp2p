import Proofs.ShuffleRISCV64Begin

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}

theorem startLoop (e : Entry b d r f s m) :
    ∃ v c, Segment b d (buffers b d r f s).fixed 0 s m 8 v c ∧
      Inv b d r f s m v c ∧ v.pc = b+20 ∧
      v.reg 6 = word (buffers b d r f s).count ∧ Delta (buffers b d r f s).Scratch s.mem v.mem := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  obtain ⟨t,o,entry,ip,stack,ptr,arg,drbg,pre,nv,ret⟩ := reserve e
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
  obtain ⟨v,c,init,pc,wm,sp,rem,keep⟩ :=
    initializeStack (q := q) ip (e.board.of_system entry.system) (entry.view e.view)
      (e.text (t := t) pre.scratch) g (pre.pass e.access) e.frameRAM rfl e.argsRAM
       stack ptr arg drbg first count
  have full := entry.append init
  have dlt : Delta q.Scratch s.mem v.mem := by rw [wm]; exact pre.trans (setup_delta g _)
  refine ⟨v,c,full,⟨dlt.scratch,sp,nv.trans keep,?_,?_,full.view e.view,full.system⟩,
    pc,rem,dlt⟩
  · rw [wm]; exact setup_slots _ _
  · rw [wm]; exact (setup_keep q _ 5 (by decide) (by decide)).trans ret

end Libp2p.Shuffle.RISCV64
