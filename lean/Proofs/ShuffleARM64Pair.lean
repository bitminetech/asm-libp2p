import Proofs.ShuffleARM64Draw

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : State}

theorem Inv.exchangeStep (e : Entry b d r f s) (h : Inv b d r f s t)
    (ip : t.pc = b+64) {p k : Nat}
    (hp : p < (buffers b d r f s).count) (hk : k < (buffers b d r f s).count)
    (sel : t.mem.read64 (buffers b d r f s).sp = word p)
    (last : t.mem.read64 ((buffers b d r f s).sp+24) = word k) :
    ∃ v, Segment b d ((buffers b d r f s).plan p k) 16 t 24 v ∧
      Inv b d r f s v ∧ v.pc = b+32 ∧
      v.readReg64 .x4 = word k ∧ v.mem = swap (buffers b d r f s) t.mem p k := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  obtain ⟨y,p1,live,pc1,mem,stack,cnt,idx,lastIdx,keep⟩ :=
    loadPair (q := q) ip h.live (e.text (t := t) h.stable)
      g (h.stable.pass e.access) (e.align h.sp) h.sp p k sel h.slots.base last
  have stable : Delta q.Writes s.mem y.mem := by rw [mem];exact h.stable
  obtain ⟨v,p2,run,pc2,wm,sp,rem,nv⟩ :=
    exchangePair (q := q) pc1 live
      (e.text (t := y) stable) g (stable.pass e.access)
      (fun v h => e.text (t := v) (stable.trans (h.mono (fun _ x => .inr (.inr x))))) hp hk idx lastIdx
  rw [mem] at wm
  have sw : Delta q.Active t.mem v.mem := by rw [wm];exact swap_frame g hp hk _
  have both := p1.append p2
  refine ⟨v,both,⟨h.stable.trans (sw.mono (fun _ x => .inr (.inr x))),
    sp.trans stack,(h.nv.trans keep).trans nv,h.slots.swap g sw,
    (sw.swapLane g 40 (by decide)).trans h.link,
    (sw.swapLane g 32 (by decide)).trans h.fp,
    run⟩,pc2,rem.trans cnt,wm⟩

end Libp2p.Shuffle.ARM64
