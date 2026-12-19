import Models.ShuffleRISCV64Loop
import Proofs.ShuffleRISCV64Pair

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}

theorem Inv.loop (e : Entry b d r f s m) (n : Nat) (h : Inv b d r f s m t a)
    (atPC : t.pc = b+20) (rem : t.reg 6 = word n)
    (fit : n ≤ (buffers b d r f s).count) :
    ∃ v c, Loop b d r f s n
        (choices ((buffers b d r f s).key t.mem) ((buffers b d r f s).counter t.mem) n)
        t a v c ∧
      Inv b d r f s m v c ∧ v.pc = b+74 ∧ Result (buffers b d r f s) t.mem v.mem n := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  induction n using Nat.strongRecOn generalizing t a with
  | ind n ih =>
    change n ≤ q.count at fit
    obtain ⟨y,o,testRun,hy,ymem,yrem,yip⟩ := h.tested e atPC
    have small : (t.reg 6).toNat = n := by
      rw [rem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by have := g.fit;omega)]
    rw [small] at yip
    by_cases stop : n ≤ 1
    · rw [if_pos stop] at yip
      have nil : choices (q.key t.mem) (q.counter t.mem) n = [] := by
        have : n < 2 := by omega
        interval_cases n <;> rfl
      rw [nil]
      refine ⟨y,o,.stop stop testRun,hy,yip,?_⟩
      rw [ymem]
      exact Result.stop _ _ stop
    rw [if_neg stop] at yip
    match n with
    | 0 | 1 => omega
    | n+2 =>
      obtain ⟨u,w,v,c,before,ready,draw,safe,hv,pre,delta,cnt,ip,sel,last⟩ :=
        hy.drawStep e (n+2) (by omega) fit yip (yrem.trans rem)
      rw [ymem] at pre
      let p := chosen q u.mem (n+2)
      have lt : p < n+2 := chosen_lt g _ (by omega) fit
      obtain ⟨z,l,post,hz,pcz,rz,mem⟩ :=
        hv.exchangeStep e ip (Nat.lt_of_lt_of_le lt fit) (by omega : n+1 < q.count) sel last
      obtain ⟨out,j,rest,done,pcOut,res⟩ :=
        ih (n+1) (by omega) hz pcz rz (show n+1 ≤ q.count by omega)
      have sw : Delta q.Active v.mem z.mem := by
        rw [mem]
        exact swap_frame g (Nat.lt_of_lt_of_le lt fit) (by omega) _
      have trail := (Delta.draw g delta).trans (sw.mono (Q := q.Writes) (fun _ a => .inr (.inr a)))
      have ck := (pre.scratch.trans trail).keyEq g
      have advance := (sw.counterEq g (fun _ a b => (g.data _ (g.member b)).2 a)).trans cnt
      have cm := pre.counterEq g g.input
      rw [cm] at advance
      rw [ck,advance] at rest
      rw [mem] at res
      refine ⟨out,j,?_,done,pcOut,Result.before fit g pre (Result.step g fit delta cnt res)⟩
      rw [choices,show pick (q.key t.mem) (q.counter t.mem) (n+2) = p from (pre.picked g).symm]
      exact .step lt fit (testRun.append before) ready draw safe post rest

end Libp2p.Shuffle.RISCV64
