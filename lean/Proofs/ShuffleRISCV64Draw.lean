import Proofs.ShuffleRISCV64Inv

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}

theorem Inv.drawStep (e : Entry b d r f s m) (h : Inv b d r f s m t a) (n : Nat)
    (pos : 0 < n) (hi : n ≤ (buffers b d r f s).count)
    (ip : t.pc = b+26) (rem : t.reg 6 = word n) :
    ∃ u w v c, Segment b d (buffers b d r f s).fixed 10 t a 16 u w ∧
      Ready b d r f s u ∧ Draw b d r f u w v c ∧
      CallSafe b d r f u w v c ∧ Inv b d r f s m v c ∧
      Delta (buffers b d r f s).Scratch t.mem u.mem ∧
      Delta (buffers b d r f s).DrawWrites u.mem v.mem ∧
      (buffers b d r f s).counter v.mem = (buffers b d r f s).counter u.mem + 1 ∧
      v.pc = b+40 ∧
      v.mem.read64 (buffers b d r f s).sp = word (chosen (buffers b d r f s) u.mem n) ∧
      v.mem.read64 ((buffers b d r f s).sp+24) = word (n-1) := by
  let q := buffers b d r f s
  have g : q.Valid := e.valid
  change n ≤ q.count at hi
  obtain ⟨y,o,p1,pc1,yMem,stack,keep1⟩ :=
    prepare (q := q) ip (e.board.of_system h.system) h.view (e.text (t := t) h.stable)
      g (h.stable.pass e.access) e.frameRAM rfl
       h.sp
  rw [rem] at yMem
  have pre : Delta q.Scratch t.mem y.mem := by rw [yMem];exact prep_delta q g _ _
  have slots : Slots q y.mem := by rw [yMem];exact h.slots.prepared _
  obtain ⟨u,w,p2,entry,usp,arg,dst,ret,uMem,keep2⟩ :=
    go (q := q) pc1 (e.board.of_system (h.system.trans p1.system)) (p1.view h.view)
      (e.text (t := y) (h.stable.trans pre.scratch))
      g (pre.pass (h.stable.pass e.access)) e.frameRAM stack slots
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
    refine ⟨entry,usp,arg,dst,ret,h.stable.trans pushed.scratch,?_⟩
    rw [bound,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by have := g.fit;omega)]
    exact pos
  have runBefore := p1.append p2
  have sys := h.system.trans runBefore.system

  obtain ⟨v,c,call,safe,abi,after,chosenWord,cnt⟩ :=
    invoke e ready (e.board.of_system sys) (runBefore.view h.view) n bound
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

  have inv : Inv b d r f s m v c :=
    ⟨ready.stable.trans (Delta.draw g after),
      abi.2.1.trans usp,
      keep.trans abi.1,finalSlots,finalLink,
      abi.2.2.2.2.2,sys.trans abi.2.2.2.2.1⟩
  refine ⟨u,w,v,c,runBefore,ready,call,safe,inv,pushed,after,cnt,
    abi.2.2.1.trans ret,chosenWord,?_⟩
  refine (stored 24 (by decide) (by decide)).trans ((prep_last _ _ _).trans ?_)
  have hn : n = n-1+1 := by omega
  conv => lhs; rw [hn]
  unfold word
  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _

end Libp2p.Shuffle.RISCV64
