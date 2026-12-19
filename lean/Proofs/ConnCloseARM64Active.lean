import Proofs.ConnCloseARM64Send
import Requirements.ConnCloseARM64Execution

namespace Libp2p.ConnClose.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem transition (e : Boundary c s) (env : Environment c s) (live : active c.a.q)
    (h : At c s t (c.base+52)) (state : t.readReg64 .x0 = c.a.state) (request : t.readReg64 .x1 = c.a.input)
    (actions : t.readReg64 .x2 = c.a.actions) (now : t.readReg64 .x3 = c.a.now)
    (prev : Untouched c.a s.mem t.mem) :
    ∃ log u, ActiveRun c t log u ∧ At c s u (c.base+140) ∧
      sendState c c.a.q.send (marked c s) (project c.a u.mem) := by
  obtain ⟨d,rd,hd,site,same,_⟩ := toTeardown e h state request actions now
  have pr := prev.trans same
  have data : d.mem.read64 c.a.input = c.a.q.close.reason := by
    have byte : Unchanged s.mem d.mem c.a.input 8 :=
      fun _ hx => pr _ (Args.data_of (p:=c.a.input) (n:=16) (by simp [Args.buffers]) (hx.within (by decide)))
    rw [byte.whole]
    exact (initialData e).reason
  have off : d.mem.read64 (c.a.input+8) = word (ConnTeardown.conn c.a.q.close) := by
    have byte : Unchanged s.mem d.mem (c.a.input+8) 8 :=
      fun _ hx => pr _ (Args.readable e.geometry .selected hx)
    rw [byte.whole,(e.geometry.setup live).1]
    exact (initialData e).selected
  have clock : d.mem.read64 c.a.now = c.a.q.close.now := by
    rw [(pr.buffer (p:=c.a.now) (n:=8) (by simp [Args.buffers])).whole]
    exact (initialData e).time live
  obtain ⟨tr,f,rf,hf,post⟩ := invokeTeardown e (env.teardown live) hd site pr data off clock
  obtain ⟨slot,hdr⟩ := env.record live _ post
  obtain ⟨a,ra,ha,ma,a0,a1,a4⟩ := getSlot e hf slot
  obtain ⟨b,rb,hb,mb,b0,b1,b4,b5⟩ := readGen e ha a0 a1 a4 (by rw [ma];exact hdr : a.mem.read64 c.a.connection = c.a.q.header)
  obtain ⟨g,rg,hg,mg,g0,g1,g4,g5,g6⟩ := seven e hb b0 b1 b4 b5
  obtain ⟨j,rj,hj,mj,j0,j1,j4,j5⟩ := prepareMark e hg g0 g1 g4 g5 g6
  obtain ⟨l,rl,hl,ml,l0,l1,l2⟩ := mark e hj j0 j1 j4 j5
  rw [mj,mg,mb,ma] at ml
  obtain ⟨n,rn,hn,ns,step,_⟩ := toMakehandle e hl l0 l1 l2
  have work : marked c s (project c.a l.mem) :=
    ⟨_,post,congrArg (project c.a) ml.symm⟩
  have markedWord : n.mem.read64 c.a.connection = closingWord c.a.q.header := by
    have eq : Unchanged l.mem n.mem c.a.connection 8 :=
      fun _ hx => step _ (Args.readable e.geometry .header hx)
    rw [eq.whole,ml,savedHere]
    rfl
  obtain ⟨w,rw',hw,intact,value⟩ := invokeHandle e (env.handle live) hn ns (carry work step) markedWord live
  have picked : w.mem.read64 (c.a.input+8) = word (offset c.a.q) := by
    have eq : Unchanged l.mem w.mem (c.a.input+8) 8 :=
      fun _ hx => (step.trans intact) _ (Args.readable e.geometry .selected hx)
    have apart : disjoint c.a.state c.a.extent c.a.input 16 := by
      have sep := e.geometry.separate
      simp only [Args.buffers,List.pairwise_cons,List.mem_cons,List.not_mem_nil] at sep
      exact sep.1 _ (.inl rfl)
    rw [eq.whole,ml]
    refine Eq.trans (Unchanged.whole (keepStore _ _ ?_)) slot
    exact (apart.left (i:=offset c.a.q) (k:=8) (by have := e.geometry.valid;omega)).right (i:=8) (by decide)
  obtain ⟨y,ry,hy,my,y0,y1,y2⟩ := notifyArgs e hw picked
  obtain ⟨v,rv,hv,vs,untouched,away⟩ := toSend e hy y0 y1 y2
  have preserved : marked c s (project c.a y.mem) := by
    rw [my]
    exact carry work (step.trans intact)
  have arg : v.mem.read64 (c.frame+48) = c.a.q.send.handle := by
    refine (shield e away 48 ⟨48,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    rw [my]
    exact value
  obtain ⟨u,ru,hu,answer⟩ := invokeSend e (env.send live) (e.geometry.notification live).1 hv vs
    (carry preserved untouched) arg
  exact ⟨⟨(d,tr,f),(n,w),(v,u)⟩,u,⟨rd,rf,
    ((((ra.append rb).append rg).append rj).append rl).append rn,rw',ry.append rv,ru,rfl⟩,hu,answer⟩


end Libp2p.ConnClose.ARM64
