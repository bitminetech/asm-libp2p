import Proofs.ConnTeardownRISCV64Collect
import Proofs.ConnTeardownRISCV64Position
import Proofs.ConnTeardownRISCV64Describe
import Proofs.ConnTeardownPack
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


variable {r : StreamKill.Request}

private theorem absent (hr : word (StreamFree.gossip r.free) = 0) :
    envelope c.a r = updateWord (linked c.a r) 120 0 := by
  rw [envelope,if_pos hr,rooted,hr]

theorem gossipRow (e : Boundary c p s) (member : Member c.a.q r)
    (data : ∀ n, Untouched c.a m n → StreamData c.a r n.read64)
    (h : At c p s t (c.base+260)) (tr : Tracked c.a c.frame m (view p t) (linked c.a r))
    (j0 : t.regs.get? .x10 = some (c.a.state))
    (j3 : t.regs.get? .x13 = some (c.a.stream r)) :
    ∃ u, Segment c.base c.caller t (gossipEvents c r) u ∧
    At c p s u (c.base+344) ∧ Tracked c.a c.frame m (view p u) (envelope c.a r) ∧
    u.regs.get? .x10 = some (c.a.state) := by
  obtain ⟨a,ra,ha,ma,a0,a3,a6⟩ := readKind e member h j0 j3 (data _ tr.1).kind
  have ta := Tracked.move (remember e tr 120 (0) (by decide) (by decide) (by decide)) ma
  by_cases kind : r.kind - 1 < 2
  · obtain ⟨b,rb,hb,mb,b0,b3⟩ := skipKindNo e ha a6 kind
    have tb := Tracked.move ta mb
    obtain ⟨d,rd,hd,md,d0,d6⟩ := readPeer e member hb (b0.trans a0) (b3.trans a3) (data _ tb.1).peer
    have td := Tracked.move tb md
    rw [gossipEvents,if_pos kind,optionalEvents]
    by_cases peer : r.free.peer = -1
    · obtain ⟨u,ru,hu,mu,u0⟩ := missingYes e hd d6 peer
      have zero : word (StreamFree.gossip r.free) = 0 := by simp [StreamFree.gossip,peer,word]
      rw [if_pos peer, absent zero]
      exact ⟨u,(ra.append rb).append (rd.append ru),hu,Tracked.move td mu,u0.trans d0⟩
    obtain ⟨v,rv,hv,mv,v0,v6⟩ := missingNo e hd d6 peer
    obtain ⟨u,ru,hu,tu,u0⟩ := collectRow e member kind peer data hv (Tracked.move td mv)
      (v0.trans d0) (v6.trans d6)
    rw [if_neg peer]
    exact ⟨u,(ra.append rb).append ((rd.append rv).append ru),hu,tu,u0⟩
  have ge : 2#64 ≤ r.kind-1 := by simp [BitVec.le_def,BitVec.lt_def] at kind ⊢; omega
  obtain ⟨u,ru,hu,mu,u0⟩ := skipKindYes e ha a6 ge
  have no : ¬ (r.free.kind = 1 ∨ r.free.kind = 2) := fun k => kind ((gossipKind _).mpr k)
  have zero : word (StreamFree.gossip r.free) = 0 := by
    rw [StreamFree.gossip, if_neg (fun h => no h.1)]; rfl
  rw [gossipEvents,if_neg kind,absent zero]
  exact ⟨u,ra.append ru,hu,Tracked.move ta mu,u0.trans a0⟩

theorem marshal (e : Boundary c p s) (member : Member c.a.q r)
    (data : ∀ n, Untouched c.a (view p t) n → StreamData c.a r n.read64)
    (h : At c p s t (c.base+40)) :
    ∃ u, Segment c.base c.caller t (prepareEvents c r) u ∧
    At c p s u (c.base+352) ∧ Tracked c.a c.frame (view p t) (view p u) (envelope c.a r) ∧
    u.regs.get? .x10 = some (c.a.state) ∧
    u.regs.get? .x11 = some (c.frame+64) ∧
    u.regs.get? .x12 = some (c.a.actions) := by
  obtain ⟨a,ra,ha,ta,a0,a3,a4,a5⟩ := position e member h (data _ (fun _ _ => rfl))
  obtain ⟨b,rb,hb,tb,b0,b3,_,b5⟩ := description e member data ha ta a0 a3 a4 a5
  obtain ⟨d,rd,hd,td,d0,d3,d5,d7⟩ := identityFields e member data hb tb b0 b3 b5
  obtain ⟨f,rf,hf,tf,f0,f3⟩ := successorSlot e hd td d0 d3 d5 d7
  obtain ⟨g,rg,hg,tg,g0⟩ := gossipRow e member data hf tf f0 f3
  obtain ⟨u,ru,hu,mu,u0,u1,u2⟩ := killArgs e hg g0
  exact ⟨u,(((((ra.append rb).append rd).append rf).append rg).append ru),hu,
    Tracked.move tg mu,u0,u1,u2⟩

end Libp2p.ConnTeardown.RISCV64
