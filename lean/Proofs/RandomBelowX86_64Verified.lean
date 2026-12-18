import Proofs.RandomBelowX86_64Covered
import Proofs.RandomBelowFrame

namespace Libp2p.RandomBelow.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

theorem verified (e : Entry b d r s) :
    ∃ u v t, Run b d r s u v t ∧ Safe b d r s u v ∧ Ready b d r s u ∧
      Correct b d r s t ∧ ABI s t ∧ Frame (buffers b d r s) s.mem.read t.mem.read := by
  let q := buffers b d r s
  obtain ⟨u,pre,p,keep,sel,addr⟩ := reach e
  have ce := p.call e
  obtain ⟨h,i,v,crun,csafe,_,cok,abi,frame⟩ := RandomBlock.X86_64.verified ce
  have cout := cok.2
  rw [p.layout] at cout frame
  have ret : Returned q (byteView s.mem) (byteView u.mem) (byteView v.mem) :=
    ⟨p.stable,frame,cout⟩
  have room : 32 ≤ q.size := by change 32 ≤ 48; decide
  have g := e.valid
  have code : codeAt b d v.mem := by
    intro j hj
    obtain ⟨l,k,c,z⟩ := g.offText j hj
    exact (ret.frameAll g room _ l k c z).trans (e.code j hj)
  have stack : v.regs.rsp = q.pack := by rw [abi.2.2.1,p.sp];exact BitVec.sub_add_cancel _ _
  have slot := (ret.localWord g 32 (by decide) (by decide : 32+8 ≤ 48)).trans sel
  have link := (ret.localWord g 40 (by decide) (by decide : 40+8 ≤ 48)).trans addr
  obtain ⟨w,initRun,init,mem,sp,ptr,ok,sv⟩ := setup (q := q)
    (x := low (RandomBlock.reference (seed q (byteView s.mem)))) (n := bound q (byteView s.mem))
    (abi.2.1.trans p.link) abi.2.2.2 code stack (by rw [byteView_read64];exact slot)
    (by rw [byteView_read64];exact ret.block g) (by rw [byteView_read64];exact ret.select g room)
  have back := e.textCanonical _ (Crypto.ARM64.Imported.caller_region_contains_offset _ g.wrapper 43
    (by decide : 43 < 83))
  obtain ⟨y,rounds,done⟩ := repeatRounds (q := q) (d := d) init (by decide) e.positive
    (by rw [mem];exact code) back .start
  have ym := done.mem.trans mem
  have rem : y.regs.r8 = index q (byteView s.mem) := done.rem.trans (residue_done _ _)
  obtain ⟨t,post,tm,regs,tpc,live,plat⟩ := epilogue e done.pc done.live
    (by rw [ym];exact code) (done.stack.trans sp) (done.ptr.trans ptr) rem (by rw [ym];exact link)
  rw [ym] at tm
  have fin := finish g e.positive (ret.advanced g) (ret.frameAll g room)
  refine ⟨u,v,t,⟨pre,⟨h,i,crun⟩,w,y,initRun,rounds,post⟩,⟨ce,⟨h,i,crun,csafe⟩,covered b d r s⟩,p,
    ⟨(congrArg (·.rax) regs).trans (done.ok.trans (ok.trans cok.1)),?_⟩,
    ⟨⟨plat.trans (done.abi.trans (sv.1.trans (abi.1.1.trans keep.1))),?_⟩,tpc,
      congrArg (·.rsp) regs,live⟩,?_⟩
  · rw [tm];exact fin.1
  · intro j
    refine Eq.trans ?_ ((done.nv j).trans ((sv.2 j).trans ((abi.1.2 j).trans (keep.2 j))))
    rw [regs];interval_cases j <;> rfl
  · change Frame q (byteView s.mem).read8 (byteView t.mem).read8
    rw [tm];exact fin.2

end Libp2p.RandomBelow.X86_64
