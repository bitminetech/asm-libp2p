import Proofs.ShuffleARM64Inv

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r f : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : State}

theorem Inv.drawStep (e : Entry b d r f s) (h : Inv b d r f s t) (n : Nat)
    (pos : 0 < n) (hi : n ≤ (buffers b d r f s).count)
    (ip : t.pc = b+40) (rem : t.readReg64 .x4 = word n) :
    ∃ u v, Segment b d (buffers b d r f s).fixed 10 t 16 u ∧
      Ready b d r f s u ∧ Draw b d r f u v ∧
      CallSafe b d r f u v ∧ Inv b d r f s v ∧
      Delta (buffers b d r f s).Scratch t.mem u.mem ∧
      Delta (buffers b d r f s).DrawWrites u.mem v.mem ∧
      (buffers b d r f s).counter v.mem = (buffers b d r f s).counter u.mem + 1 ∧
      v.pc = b+64 ∧
      v.mem.read64 (buffers b d r f s).sp = word (chosen (buffers b d r f s) u.mem n) ∧
      v.mem.read64 ((buffers b d r f s).sp+24) = word (n-1) := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  change n ≤ q.count at hi
  obtain ⟨y,p1,run,pc1,yMem,stack,keep1⟩ :=
    prepare (q := q) ip h.live (e.text (t := t) h.stable)
      g (h.stable.pass e.access) (e.align h.sp)
      (fun v dlt => e.text (t := v) (h.stable.trans dlt.scratch)) h.sp
  rw [rem] at yMem
  have pre : Delta q.Scratch t.mem y.mem := by rw [yMem];exact prep_delta q g _ _
  have slots : Slots q y.mem := by rw [yMem];exact h.slots.prepared _
  obtain ⟨u,p2,entry,live,usp,arg,dst,ret,uMem,keep2⟩ :=
    go (q := q) pc1 run
      (e.text (t := y) (h.stable.trans pre.scratch))
      g (pre.pass (h.stable.pass e.access)) (e.align stack) stack slots
  have pushed : Delta q.Scratch t.mem u.mem := by
    rw [uMem];exact pre
  have lane (k : Nat) (hk : k+8 ≤ 48) : u.mem.read64 (q.sp+word k) =
      y.mem.read64 (q.sp+word k) := by
    rw [uMem]
  have bound : u.mem.read64 q.sp = word n := by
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
      v.mem.read64 (q.sp+word k) = (prep q t.mem (word n)).read64 (q.sp+word k) := by
    have eq := (after.drawLane g k lo fit).trans (lane k fit)
    rw [yMem] at eq
    exact eq
  have finalSlots : Slots q v.mem :=
    ⟨(stored 8 (by decide) (by decide)).trans (h.slots.prepared _).drbg,
     (stored 16 (by decide) (by decide)).trans (h.slots.prepared _).base⟩
  have finalLink := (stored 40 (by decide) (by decide)).trans
    ((prep_keep q _ _ 5 (by decide) (by decide) (by decide)).trans h.link)
  have keep := (h.nv.trans keep1).trans keep2

  have finalFP := (stored 32 (by decide) (by decide)).trans
    ((prep_keep q _ _ 4 (by decide) (by decide) (by decide)).trans h.fp)
  have childKept : kept u v := ⟨abi.2.1,fun j => congrFun abi.1 _⟩

  have inv : Inv b d r f s v :=
    ⟨ready.stable.trans (Delta.draw g after),
      abi.2.2.1.trans usp,
      keep.trans childKept,finalSlots,finalLink,
      finalFP,abi.2.2.2.2⟩
  refine ⟨u,v,runBefore,ready,call,safe,inv,pushed,after,cnt,
    abi.2.2.2.1.trans ret,chosenWord,?_⟩
  refine (stored 24 (by decide) (by decide)).trans ((prep_last _ _ _).trans ?_)
  have hn : n = n-1+1 := by omega
  conv => lhs; rw [hn]
  unfold word
  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _

end Libp2p.Shuffle.ARM64
