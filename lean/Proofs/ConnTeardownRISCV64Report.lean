import Proofs.ConnTeardownRISCV64ReserveCall
import Proofs.ConnTeardownRISCV64Dial
import Proofs.ConnTeardownRISCV64Branch3
import Proofs.ConnTeardownRISCV64Fields
import Proofs.ConnTeardownRISCV64Notify
import Models.ConnTeardownRISCV64Report
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {before : States c.a}

theorem reserveDial (e : Boundary c p s) (env : ActionEnvironment c p s before)
    (h : At c p s t (c.base+684)) (prev : before (project c.a (view p t)))
    (in3 : t.regs.get? .x13 = some (c.a.q.flags)) (in4 : t.regs.get? .x14 = some (c.a.connection)) :
    ∃ a b, Segment c.base c.caller t (notifyEvents c) a ∧ ActionRun c p a b ∧
    At c p s b (c.base+720) ∧ b.regs.get? .x10 = some (ShellEvent.status (reservation c.a.q)) ∧
    reservedState c.a (reservation c.a.q) (marked c before) (project c.a (view p b)) := by
  obtain ⟨v,rv,hv,mv⟩ := mark e h in3 in4
  have recorded : marked c before (project c.a (view p v)) := ⟨_,prev,congrArg (project c.a) mv.symm⟩
  obtain ⟨w,rw0,hw,mw⟩ := sizeArg e hv
  have tr := Tracked.move (remember e (remember e (Tracked.start c.a c.frame (view p v)) 64 (32) (by decide) (by decide) (by decide)) 72 (9) (by decide) (by decide) (by decide)) mw
  obtain ⟨d,rd,hd,md,d0,d1⟩ := reserveArgs e hw
  obtain ⟨a,ra,ha,site,same,apart⟩ := toReserve e hd d0 d1
  have ready := Tracked.move tr md
  obtain ⟨b,rb,hb,st,post⟩ := takeSpace e env ha site (carry recorded (ready.1.trans same))
    ((shield e apart 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide)).trans (ready.read 64 _ rfl))
    ((shield e apart 72 ⟨72,by decide,by decide,by decide,rfl⟩ (by decide)).trans (ready.read 72 _ rfl))
  exact ⟨a,b,((rv.append rw0).append rd).append ra,rb,hb,st,post⟩

theorem deliver (e : Boundary c p s) (env : ActionEnvironment c p s before)
    (on : report c.a.q.flags = true)
    (h : At c p s t (c.base+720)) (status : t.regs.get? .x10 = some (ShellEvent.status (reservation c.a.q)))
    (prev : reservedState c.a (reservation c.a.q) (marked c before) (project c.a (view p t))) :
    ∃ u, Segment c.base c.caller t (deliveryEvents c) u ∧ At c p s u (c.base+776) ∧
      dialOutcome c before (project c.a (view p u)) := by
  rw [deliveryEvents]
  simp only [dialOutcome,on,if_true]
  by_cases fits : ShellEvent.Fits (reservation c.a.q)
  · rw [ShellEvent.status, if_pos fits] at status
    obtain ⟨v,rv,hv,mv⟩ := fullNo e h status rfl
    obtain ⟨off,count,tag⟩ := env.accepted fits _ prev
    obtain ⟨w,rw0,hw,mw,w3,w6⟩ := actionCursor e hv (by rw [mv];exact off) (by rw [mv];exact count)
    obtain ⟨d,rd,hd,md,d3⟩ := actionBody e hw w3 w6
    obtain ⟨f,rf,hf,mf,f3,f5⟩ := timeTag e hd (d3.trans (congrArg some (dialCursor c.a.q c.a.actions)))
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

theorem dial (e : Boundary c p s) (h : At c p s t (c.base+656))
    (prev : before (project c.a (view p t))) (in4 : t.regs.get? .x14 = some (c.a.connection))
    (flags : (view p t).read64 (c.a.connection+8) = c.a.q.flags)
    (env : report c.a.q.flags = true → ActionEnvironment c p s before) :
    ∃ u tr, DialRun c p t u tr ∧ At c p s u (c.base+776) ∧
      dialOutcome c before (project c.a (view p u)) := by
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

end Libp2p.ConnTeardown.RISCV64
