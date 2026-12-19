import Proofs.ShuffleX86_64Inv
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem linkOffset (b : Word) (d r f : Relocation) (s : Cpu) :
    (buffers b d r f s).sp - 8 = (buffers b d r f s).inner.pack + 40 :=
  (BitVec.sub_add_cancel _ _).symm

theorem Inv.drawStep (e : Entry b d r f s) (h : Inv b d r f s t) (n : Nat)
    (pos : 0 < n) (hi : n ≤ (buffers b d r f s).count)
    (ip : t.rip = b+31) (rem : t.regs.rcx = word n) :
    ∃ u v, Segment b d (buffers b d r f s).fixed 8 t 14 u ∧
      Ready b d r f s u ∧ Draw b d r f u v ∧
      CallSafe b d r f u v ∧ Inv b d r f s v ∧
      Delta (buffers b d r f s).Scratch (byteView t.mem) (byteView u.mem) ∧
      Delta (buffers b d r f s).DrawWrites (byteView u.mem) (byteView v.mem) ∧
      (buffers b d r f s).counter (byteView v.mem) = (buffers b d r f s).counter (byteView u.mem) + 1 ∧
      v.rip = b+57 ∧
      (byteView v.mem).read64 (buffers b d r f s).sp = word (chosen (buffers b d r f s) (byteView u.mem) n) ∧
      (byteView v.mem).read64 ((buffers b d r f s).sp+24) = word (n-1) := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  change n ≤ q.count at hi
  obtain ⟨y,p1,run,pc1,yMem,stack,keep1⟩ :=
    prepare (q := q) ip h.live (e.text (t := t) h.stable)
      g
      (fun v dlt => e.text (t := v) (h.stable.trans dlt.scratch)) h.sp
  rw [rem] at yMem
  have pre : Delta q.Scratch (byteView t.mem) (byteView y.mem) := by rw [yMem];exact prep_delta q g _ _
  have slots : Slots q (byteView y.mem) := by rw [yMem];exact h.slots.prepared _
  obtain ⟨u,p2,entry,live,usp,arg,dst,ret,uMem,keep2⟩ :=
    go (q := q) pc1 run
      (e.text (t := y) (h.stable.trans pre.scratch))
      e.drawTarget stack slots
  have pushed : Delta q.Scratch (byteView t.mem) (byteView u.mem) := by
    rw [uMem];exact pre.link g _ _ (linkOffset b d r f s) (by decide : 48 ≤ 48)
  have lane (k : Nat) (hk : k+8 ≤ 48) : (byteView u.mem).read64 (q.sp+word k) =
      (byteView y.mem).read64 (q.sp+word k) := by
    rw [uMem]; exact link_keep g _ _ (by decide : 48 ≤ 48) (linkOffset b d r f s) _ k hk
  have bound : (byteView u.mem).read64 q.sp = word n := by
    have x := lane 0 (by decide)
    rw [show q.sp + word 0 = q.sp by simp [word],yMem] at x
    exact x.trans (prep_sel _ _ _)
  have ready : Ready b d r f s u := by
    refine ⟨entry,live,usp,arg,dst,ret,h.stable.trans pushed.scratch,?_⟩
    rw [bound,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by have := g.fit;omega)]
    exact pos
  have runBefore := p1.append p2

  obtain ⟨v,call,safe,abi,after,chosenWord,cnt⟩ :=
    invoke e ready  n bound
  have stored (k : Nat) (lo : 8 ≤ k) (fit : k+8 ≤ 48) :
      (byteView v.mem).read64 (q.sp+word k) = (prep q (byteView t.mem) (word n)).read64 (q.sp+word k) := by
    have eq := (after.drawLane g k lo fit).trans (lane k fit)
    rw [yMem] at eq
    exact eq
  have finalSlots : Slots q (byteView v.mem) :=
    ⟨(stored 8 (by decide) (by decide)).trans (h.slots.prepared _).drbg,
     (stored 16 (by decide) (by decide)).trans (h.slots.prepared _).base⟩
  have finalLink := (stored 40 (by decide) (by decide)).trans
    ((prep_keep q _ _ 5 (by decide) (by decide) (by decide)).trans h.link)
  have keep := (h.nv.trans keep1).trans keep2

  have sp : v.regs.rsp = q.sp := by rw [abi.2.2.1,usp];exact BitVec.sub_add_cancel _ _

  have inv : Inv b d r f s v :=
    ⟨ready.stable.trans (Delta.draw g after),
      sp,
      keep.trans abi.1,finalSlots,finalLink,
      abi.2.2.2⟩
  refine ⟨u,v,runBefore,ready,call,safe,inv,pushed,after,cnt,
    abi.2.1.trans ret,chosenWord,?_⟩
  refine (stored 24 (by decide) (by decide)).trans ((prep_last _ _ _).trans ?_)
  have hn : n = n-1+1 := by omega
  conv => lhs; rw [hn]
  unfold word
  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _

end Libp2p.Shuffle.X86_64
