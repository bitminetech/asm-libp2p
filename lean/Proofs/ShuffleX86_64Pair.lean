import Proofs.ShuffleX86_64Draw
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem Inv.exchangeStep (e : Entry b d r f s) (h : Inv b d r f s t)
    (ip : t.rip = b+57) {p k : Nat}
    (hp : p < (buffers b d r f s).count) (hk : k < (buffers b d r f s).count)
    (sel : (byteView t.mem).read64 (buffers b d r f s).sp = word p)
    (last : (byteView t.mem).read64 ((buffers b d r f s).sp+24) = word k) :
    ∃ v, Segment b d ((buffers b d r f s).plan p k) 14 t 22 v ∧
      Inv b d r f s v ∧ v.rip = b+25 ∧
      v.regs.rcx = word k ∧ (byteView v.mem) = swap (buffers b d r f s) (byteView t.mem) p k := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  obtain ⟨y,p1,live,pc1,mem,stack,cnt,idx,lastIdx,keep⟩ :=
    loadPair (q := q) ip h.live (e.text (t := t) h.stable)
        h.sp p k sel h.slots.base last
  have stable : Delta q.Writes (byteView s.mem) (byteView y.mem) := by rw [mem];exact h.stable
  obtain ⟨v,p2,run,pc2,wm,sp,rem,nv⟩ :=
    exchangePair (q := q) pc1 live
      (e.text (t := y) stable) g (e.target 25 (by decide))
      (fun v h => e.text (t := v) (stable.trans (h.mono (fun _ x => .inr (.inr x))))) hp hk idx lastIdx
  rw [mem] at wm
  have sw : Delta q.Active (byteView t.mem) (byteView v.mem) := by rw [wm];exact swap_frame g hp hk _
  have both := p1.append p2
  refine ⟨v,both,⟨h.stable.trans (sw.mono (fun _ x => .inr (.inr x))),
    sp.trans stack,(h.nv.trans keep).trans nv,h.slots.swap g sw,
    (sw.swapLane g 40 (by decide)).trans h.link,

    run⟩,pc2,rem.trans cnt,wm⟩

end Libp2p.Shuffle.X86_64
