import Models.ShuffleX86_64Loop
import Proofs.ShuffleX86_64Pair
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem Inv.loop (e : Entry b d r f s) (n : Nat) (h : Inv b d r f s t)
    (atPC : t.rip = b+25) (rem : t.regs.rcx = word n)
    (fit : n ≤ (buffers b d r f s).count) :
    ∃ v, Loop b d r f s n
        (choices ((buffers b d r f s).key (byteView t.mem)) ((buffers b d r f s).counter (byteView t.mem)) n)
        t v ∧
      Inv b d r f s v ∧ v.rip = b+89 ∧ Result (buffers b d r f s) (byteView t.mem) (byteView v.mem) n := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    change n ≤ q.count at fit
    obtain ⟨y,testRun,hy,ymem,yrem,yip⟩ := h.tested e atPC
    have small : (t.regs.rcx).toNat = n := by
      rw [rem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by have := g.fit;omega)]
    rw [small] at yip
    by_cases stop : n ≤ 1
    · rw [if_pos stop] at yip
      have nil : choices (q.key (byteView t.mem)) (q.counter (byteView t.mem)) n = [] := by
        have : n < 2 := by omega
        interval_cases n <;> rfl
      rw [nil]
      refine ⟨y,.stop stop testRun,hy,yip,?_⟩
      rw [ymem]
      exact Result.stop _ _ stop
    rw [if_neg stop] at yip
    match n with
    | 0 | 1 => omega
    | n+2 =>
      obtain ⟨u,v,before,ready,draw,safe,hv,pre,delta,cnt,ip,sel,last⟩ :=
        hy.drawStep e (n+2) (by omega) fit yip (yrem.trans rem)
      rw [ymem] at pre
      let p := chosen q (byteView u.mem) (n+2)
      have lt : p < n+2 := chosen_lt g _ (by omega) fit
      obtain ⟨z,post,hz,pcz,rz,mem⟩ :=
        hv.exchangeStep e ip (Nat.lt_of_lt_of_le lt fit) (by omega : n+1 < q.count) sel last
      obtain ⟨out,rest,done,pcOut,res⟩ :=
        ih (n+1) (by omega) hz pcz rz (show n+1 ≤ q.count by omega)
      have sw : Delta q.Active (byteView v.mem) (byteView z.mem) := by
        rw [mem]
        exact swap_frame g (Nat.lt_of_lt_of_le lt fit) (by omega) _
      have trail := (Delta.draw g delta).trans (sw.mono (Q := q.Writes) (fun _ a => .inr (.inr a)))
      have ck := (pre.scratch.trans trail).keyEq g
      have advance := (sw.counterEq g (fun _ a b => (g.data _ (g.member b)).2 a)).trans cnt
      have cm := pre.counterEq g g.input
      rw [cm] at advance
      rw [ck,advance] at rest
      rw [mem] at res
      refine ⟨out,?_,done,pcOut,Result.before fit g pre (Result.step g fit delta cnt res)⟩
      rw [choices,show pick (q.key (byteView t.mem)) (q.counter (byteView t.mem)) (n+2) = p from (pre.picked g).symm]
      exact .step lt fit (testRun.append before) ready draw safe post rest

end Libp2p.Shuffle.X86_64
