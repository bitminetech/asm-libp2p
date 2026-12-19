import Proofs.ShuffleRISCV64Draw

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}

theorem Inv.exchangeStep (e : Entry b d r f s m) (h : Inv b d r f s m t a)
    (ip : t.pc = b+40) {p k : Nat}
    (hp : p < (buffers b d r f s).count) (hk : k < (buffers b d r f s).count)
    (sel : t.mem.read64 (buffers b d r f s).sp = word p)
    (last : t.mem.read64 ((buffers b d r f s).sp+24) = word k) :
    ∃ v c, Segment b d ((buffers b d r f s).plan p k) 16 t a 28 v c ∧
      Inv b d r f s m v c ∧ v.pc = b+20 ∧
      v.reg 6 = word k ∧ v.mem = swap (buffers b d r f s) t.mem p k := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  obtain ⟨y,o,p1,pc1,mem,stack,cnt,idx,lastIdx,keep⟩ :=
    loadPair (q := q) ip (e.board.of_system h.system) h.view (e.text (t := t) h.stable)
      g (h.stable.pass e.access) e.frameRAM h.sp p k sel h.slots.base last
  have stable : Delta q.Writes s.mem y.mem := by rw [mem];exact h.stable
  obtain ⟨v,c,p2,pc2,wm,sp,rem,nv⟩ :=
    exchangePair (q := q) pc1 (e.board.of_system (h.system.trans p1.system)) (p1.view h.view)
      (e.text (t := y) stable) g (stable.pass e.access) e.dataRAM rfl
       hp hk idx lastIdx
  rw [mem] at wm
  have sw : Delta q.Active t.mem v.mem := by rw [wm];exact swap_frame g hp hk _
  have both := p1.append p2
  refine ⟨v,c,both,⟨h.stable.trans (sw.mono (fun _ x => .inr (.inr x))),
    sp.trans stack,(h.nv.trans keep).trans nv,h.slots.swap g sw,
    (sw.swapLane g 40 (by decide)).trans h.link,

    both.view h.view,h.system.trans both.system⟩,pc2,rem.trans cnt,wm⟩

end Libp2p.Shuffle.RISCV64
