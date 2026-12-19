import Proofs.ConnTeardownX86_64ReserveCall
import Proofs.ConnTeardownX86_64Dial
import Proofs.ConnTeardownX86_64Branch3
import Proofs.ConnTeardownX86_64Fields
import Proofs.ConnTeardownX86_64Notify
import Models.ConnTeardownX86_64Report

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem reserveDial (e : Boundary rights c s) (env : ActionEnvironment rights c s before)
    (h : At c s t (c.base+848)) (prev : before (project c.a (view t.mem)))
    (in3 : t.regs.rcx = c.a.q.flags) (in4 : t.regs.r8 = c.a.connection) :
    ∃ a b, Segment rights c.base t (notifyEvents c) a ∧ ActionRun rights c a b ∧
    At c s b (c.base+898) ∧ b.regs.rax = ShellEvent.status (reservation c.a.q) ∧
    reservedState c.a (reservation c.a.q) (marked c before) (project c.a (view b.mem)) := by
  obtain ⟨v,rv,hv,mv⟩ := mark e h in3 in4
  have recorded : marked c before (project c.a (view v.mem)) := ⟨_,prev,congrArg (project c.a) mv.symm⟩
  obtain ⟨w,rw0,hw,mw⟩ := sizeArg e hv
  have tr := Tracked.move (remember e (remember e (Tracked.start c.a c.frame (view v.mem)) 64 (32) (by decide) (by decide) (by decide)) 72 (9) (by decide) (by decide) (by decide)) mw
  obtain ⟨d,rd,hd,md,d0,d1⟩ := reserveArgs e hw
  obtain ⟨a,ra,ha,site,same,apart⟩ := toReserve e hd d0 d1
  have ready := Tracked.move tr md
  obtain ⟨b,rb,hb,st,post⟩ := takeSpace e env ha site (carry recorded (ready.1.trans same))
    ((shield e apart 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide)).trans (ready.read 64 _ rfl))
    ((shield e apart 72 ⟨72,by decide,by decide,by decide,rfl⟩ (by decide)).trans (ready.read 72 _ rfl))
  exact ⟨a,b,((rv.append rw0).append rd).append ra,rb,hb,st,post⟩

theorem deliver (e : Boundary rights c s) (env : ActionEnvironment rights c s before)
    (on : report c.a.q.flags = true)
    (h : At c s t (c.base+898)) (status : t.regs.rax = ShellEvent.status (reservation c.a.q))
    (prev : reservedState c.a (reservation c.a.q) (marked c before) (project c.a (view t.mem))) :
    ∃ u, Segment rights c.base t (deliveryEvents c) u ∧ At c s u (c.base+957) ∧
      dialOutcome c before (project c.a (view u.mem)) := by
  rw [deliveryEvents]
  simp only [dialOutcome,on,if_true]
  by_cases fits : ShellEvent.Fits (reservation c.a.q)
  · rw [ShellEvent.status, if_pos fits] at status
    obtain ⟨v,rv,hv,mv⟩ := fullNo e h status rfl
    obtain ⟨off,count,tag⟩ := env.accepted fits _ prev
    obtain ⟨w,rw0,hw,mw,w3,w6⟩ := actionCursor e hv (by rw [mv];exact off) (by rw [mv];exact count)
    obtain ⟨d,rd,hd,md,d3⟩ := actionBody e hw w3 w6
    obtain ⟨f,rf,hf,mf,f3,f5⟩ := timeTag e hd (d3.trans (dialCursor c.a.q c.a.actions))
      (by rw [md,mw,mv];exact tag)
    obtain ⟨g,rg,hg,mg,g3⟩ := reasonArg e fits hf f3 f5
    obtain ⟨u,ru,hu,mu⟩ := reasonValue e fits hg g3
    rw [if_pos fits]
    refine ⟨u,((((rv.append rw0).append rd).append rf).append rg).append ru,hu,?_⟩
    rw [if_pos fits,mu,mg,mf,md,mw,mv]
    exact ⟨_,⟨_,prev,rfl⟩,rfl⟩
  · rw [ShellEvent.status, if_neg fits] at status
    obtain ⟨u,ru,hu,mu⟩ := fullYes e h status (by decide)
    rw [if_neg fits]
    exact ⟨u,ru,hu,by rw [if_neg fits,mu]; exact prev⟩

theorem dial (e : Boundary rights c s) (h : At c s t (c.base+815))
    (prev : before (project c.a (view t.mem))) (in4 : t.regs.r8 = c.a.connection)
    (flags : (view t.mem).read64 (c.a.connection+8) = c.a.q.flags)
    (env : report c.a.q.flags = true → ActionEnvironment rights c s before) :
    ∃ u tr, DialRun rights c t u tr ∧ At c s u (c.base+957) ∧
      dialOutcome c before (project c.a (view u.mem)) := by
  obtain ⟨a,ra,ha,ma,a3,a4,a5⟩ := readFlags e h in4 flags
  by_cases inward : c.a.q.flags &&& 1 = 0
  · obtain ⟨u,ru,hu,mu⟩ := inboundYes e ha a5 inward
    have off : report c.a.q.flags = false := by simp only [report,inward];simp
    refine ⟨u,none,?_,hu,?_⟩
    · simp only [DialRun,off,Bool.false_eq_true,if_false,flagEvents,inward,if_true]
      exact ⟨ra.append ru,trivial⟩
    · rw [mu,ma];simp only [dialOutcome,off,Bool.false_eq_true,if_false];exact prev
  obtain ⟨b,rb,hb,mb,b3,b4⟩ := inboundNo e ha a5 inward
  obtain ⟨d,rd,hd,md,d3,d4,d5⟩ := reported e hb (b3.trans a3) (b4.trans a4)
  by_cases fresh : c.a.q.flags &&& 256 = 0
  · obtain ⟨f,rf,hf,mf,f3,f4⟩ := alreadyNo e hd d5 fresh
    have on : report c.a.q.flags = true := by
      simp only [report,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
      exact ⟨inward,fresh⟩
    obtain ⟨x,y,rx,ry,hy,st,res⟩ := reserveDial e (env on) hf
      (by rw [mf,md,mb,ma];exact prev) (f3.trans d3) (f4.trans d4)
    obtain ⟨u,ru,hu,post⟩ := deliver e (env on) on hy st res
    refine ⟨u,some (x,y),?_,hu,post⟩
    simp only [DialRun,on,if_true,flagEvents,if_neg inward]
    exact ⟨x,y,(((ra.append rb).append rd).append rf).append rx,ry,ru,rfl⟩
  obtain ⟨u,ru,hu,mu⟩ := alreadyYes e hd d5 fresh
  have off : report c.a.q.flags = false := by
    have eq : (c.a.q.flags &&& 256 == 0) = false := beq_eq_false_iff_ne.mpr fresh
    rw [report,eq,Bool.and_false]
  refine ⟨u,none,?_,hu,?_⟩
  · simp only [DialRun,off,Bool.false_eq_true,if_false,flagEvents,if_neg inward]
    exact ⟨((ra.append rb).append rd).append ru,trivial⟩
  · rw [mu,md,mb,ma];simp only [dialOutcome,off,Bool.false_eq_true,if_false];exact prev

end Libp2p.ConnTeardown.X86_64
