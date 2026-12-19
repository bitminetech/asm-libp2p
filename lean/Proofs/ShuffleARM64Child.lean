import Proofs.ShuffleARM64Block
namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

open Crypto.ARM64.Imported (canRead_write64 canWrite_write64 write64_cells_outside caller_outside_delta)

theorem verifiedForShuffle (e : Entry b d r s) :
    ∃ u v t, Run b d r s u v t ∧ Safe b d r s u v ∧ Ready b d r s u ∧
      Correct b d r s t ∧ ABI s t ∧ Frame (buffers b d r s) s.mem.read8 t.mem.read8 ∧
      (∀ p, ¬(buffers b d r s).localArea.Contains p → ¬(buffers b d r s).child.owned.Contains p →
        ¬(buffers b d r s).child.counter.Contains p → ¬(buffers b d r s).selection.Contains p →
        t.mem.cells p = s.mem.cells p) ∧
      (∀ p n, s.mem.canRead p n = true → t.mem.canRead p n = true) ∧
      (∀ p n, s.mem.canWrite p n = true → t.mem.canWrite p n = true) := by
  let q := buffers b d r s
  obtain ⟨u,pre,p,keep,sv⟩ := reach e
  have ce := p.call e
  obtain ⟨h,i,v,crun,csafe,_,cok,abi,frame,cells,read,write⟩ := RandomBlock.ARM64.verifiedForShuffle ce
  have cout := cok.2
  rw [p.layout] at cout frame cells
  have ret : AccessAfter q s.mem u.mem v.mem := ⟨⟨p.stable,frame,cout⟩,cells,read⟩
  have room : 32 ≤ q.size := by change 32 ≤ 64; decide
  have g := e.valid
  have code := preserveText b d _ v.mem e.code (ret.text g room)
  have stack := abi.2.2.1.trans p.sp
  have aligned := (RandomBlock.ARM64.sp_alignment v).mpr (by rw [stack];exact e.packAlign)
  have slot := (ret.localWord g 32 (by decide) (by decide : 32+8 ≤ 64)).trans sv.1
  have slotOk := ret.slotAccess g e.access room
  have block : v.mem.canRead q.pack 8 = true := by
    simpa [word,RandomBlock.word] using ret.localRead g e.access 0 (by decide : 0+8 ≤ 64)
  obtain ⟨w,initRun,init,mem,sp,ptr,ok,nv,stable⟩ := setup (q := q)
    (abi.2.2.2.1.trans p.link) abi.2.2.2.2 code stack aligned slot (ret.block g)
    (ret.select g room) (ret.localRead g e.access 32 (by decide : 32+8 ≤ 64)) block slotOk.1
  obtain ⟨y,rounds,done⟩ := repeatRounds (q := q) (d := d) init (by decide) e.positive
    (by rw [mem];exact code) .start
  have ym := done.mem.trans mem
  have keptY : kept s y := by
    refine ⟨done.abi.trans (stable.trans (abi.2.1.trans keep.1)),?_⟩
    intro j
    rw [done.nv,nv,abi.1];exact keep.2 j
  have rem : y.readReg64 .x4 = index q s.mem := done.rem.trans (residue_done _ _)
  obtain ⟨t,post,tm,tsp,tpc,live,tok,tnv,tst⟩ := epilogue e
    (by rw [ym];exact code) done.live done.pc (done.stack.trans sp) keptY
    (done.ptr.trans ptr) rem (by rw [ym];exact slotOk.2)
    (by rw [ym];exact (ret.localWord g 48 (by decide) (by decide : 48+8 ≤ 64)).trans sv.2.1)
    (by rw [ym];exact (ret.localWord g 56 (by decide) (by decide : 56+8 ≤ 64)).trans sv.2.2)
    (by rw [ym];exact ret.localRead g e.access 48 (by decide : 48+8 ≤ 64))
    (by rw [ym];exact ret.localRead g e.access 56 (by decide : 56+8 ≤ 64))
  rw [ym] at tm
  have fin := finish g e.positive (ret.advanced g) (ret.frameAll g room)
  refine ⟨u,v,t,⟨pre,⟨h,i,crun⟩,w,y,initRun,rounds,post⟩,⟨ce,⟨h,i,crun,csafe⟩,covered b d r s⟩,p,
    ⟨tok.trans (done.ok.trans (ok.trans cok.1)),?_⟩,⟨tnv,tst,tsp,tpc,live⟩,?_,?_,?_,?_⟩
  · rw [tm];exact fin.1
  · rw [tm];exact fin.2
  · rw [tm]
    intro a loc stk count selOut
    exact (write64_cells_outside _ _ _ _ (caller_outside_delta _ g.slot _ selOut)).trans
      ((cells a (g.outside room a loc) stk count).trans (p.stable.frame a loc stk))
  · rw [tm]
    intro a n h
    exact canRead_write64 _ _ _ _ _ (read a n (p.stable.read _ _ h))
  · rw [tm]
    intro a n h
    rw [canWrite_write64]
    exact write a n (by rw [p.stable.write];exact h)

end Libp2p.RandomBelow.ARM64
