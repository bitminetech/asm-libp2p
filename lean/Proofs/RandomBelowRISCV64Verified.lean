import Proofs.RandomBelowRISCV64Covered
import Proofs.RandomBelowFrame

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000


theorem preserved.trans {u : CPU} (a : preserved s t) (h : preserved t u) : preserved s u :=
  ⟨h.1.trans a.1,fun i hi => (h.2 i hi).trans (a.2 i hi)⟩

theorem verified (e : Entry b d r s m) :
    ∃ u a v c t n, Run b d r s m u a v c t n ∧ Safe b d r s u a v c ∧ Ready b d r s u ∧
      Correct b d r s t ∧ ABI s t m n ∧ Frame (buffers b d r s) s.mem.read8 t.mem.read8 := by
  let q := buffers b d r s
  obtain ⟨u,a,pre,p,keep,sel,addr⟩ := reach e
  have ab := e.board.of_system pre.system
  have ce := p.call e ab (pre.view e.view)
  obtain ⟨h,o,i,l,v,c,crun,csafe,_,cok,abi,frame,cells,read⟩ :=
    RandomBlock.RISCV64.verifiedForDraw ce
  have cout := cok.2
  rw [p.layout] at cout frame cells
  have ret : AccessAfter q s.mem u.mem v.mem := ⟨⟨p.stable,frame,cout⟩,cells,read⟩
  have room : 32 ≤ q.size := by change 32 ≤ 48; decide
  have g := e.valid
  have code := keepText (t := v) e.text (ret.text g room)
  have slot := (ret.localWord g 32 (by decide) (by decide : 32+8 ≤ 48)).trans sel
  have link := (ret.localWord g 40 (by decide) (by decide : 40+8 ≤ 48)).trans addr
  have slotOk := ret.slotAccess g e.access room
  have sys := abi.2.2.2.2.1
  have vw := abi.2.2.2.2.2
  have board := ab.of_system sys
  have block : v.mem.canRead q.pack 8 = true := by
    simpa [word,RandomBlock.word] using ret.localRead g e.access 0 (by decide : 0+8 ≤ 48)
  have ha := accessAt e.localRAM e.localAligned 32 (by decide) (by decide)
  obtain ⟨w,f,initRun,init,mem,sp,ptr,ok,sv⟩ := setup (q := q)
    (abi.2.2.1.trans p.link) board vw code (abi.2.1.trans p.sp) slot (ret.block g) (ret.select g room)
    ⟨ha,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr ha.2,
      ret.localRead g e.access 32 (by decide : 32+8 ≤ 48)⟩⟩
    ⟨⟨e.localRAM.prefix (by decide : 8 ≤ 48),e.localAligned⟩,
      (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr e.localAligned,block⟩⟩
    ⟨⟨e.slotRAM,g.aligned⟩,(Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr g.aligned,slotOk.1⟩⟩
  have wc := keepText (t := w) code (by intro _ _;rw [mem])
  have wb := board.of_system initRun.system
  obtain ⟨y,j,rounds,done,sysY,viewY⟩ := repeatRounds (q := q) init (by decide) e.positive
    wc wb (initRun.view vw) .start
  have ym := done.mem.trans mem
  have rem : y.reg 7 = index q s.mem := done.rem.trans (residue_done _ _)
  have ky := ((keep.trans abi.1).trans sv).trans done.nv
  obtain ⟨t,n,post,tm,tsp,tpc,ra,tok,tnv⟩ := epilogue e (wb.of_system sysY) viewY
    (keepText code (by intro _ _;rw [ym])) done.pc (done.stack.trans sp) ky (by rw [ym];exact link)
    (done.ptr.trans ptr) rem (by rw [ym];exact slotOk.2)
    (by rw [ym];exact ret.localRead g e.access 40 (by decide : 40+8 ≤ 48))
  rw [ym] at tm
  have fin := finish g e.positive (ret.advanced g) (ret.frameAll g room)
  refine ⟨u,a,v,c,t,n,⟨pre,⟨h,o,i,l,crun⟩,w,f,y,j,initRun,rounds,post⟩,
    ⟨ce,⟨h,o,i,l,crun,csafe⟩,covered b d r s⟩,p,⟨tok.trans (done.ok.trans (ok.trans cok.1)),?_⟩,
    ⟨tnv,tsp,tpc,ra,(((pre.system.trans sys).trans initRun.system).trans sysY).trans post.system,
      post.view viewY⟩,?_⟩
  · rw [tm];exact fin.1
  · rw [tm];exact fin.2

end Libp2p.RandomBelow.RISCV64
