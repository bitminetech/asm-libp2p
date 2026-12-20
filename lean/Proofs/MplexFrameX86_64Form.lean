import Models.MplexFrameX86_64Route
import Proofs.MplexFrameX86_64Fill
import Proofs.MplexFrameX86_64Neighbours
import Proofs.MplexFrameX86_64PeerWords
import Proofs.MplexFrameX86_64Invoke1
import Proofs.MplexFrameX86_64Closing
import Proofs.MplexFrameX86_64Shield
import Proofs.MplexFrameX86_64Branch3

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem form (e : Boundary rights c s) (cl : closing c.a.q)
    (data : FrameData c.a (view t.mem)) (h : At c s t (c.base+478))
    (t0 : t.regs.rdi = c.a.state)
    (t4 : t.regs.r8 = c.a.connection)
    (t3 : t.regs.rcx = index c.a.q)
    (slot : (view t.mem).read64 (c.frame+88) = lookup c.a.q)
    (saved : (view t.mem).read64 (c.frame+48) = word (offset c.a.q)) :
    ∃ u, Segment rights c.base t (formEvents c) u ∧
      At c s u (c.base+925) ∧ u.regs.rdi = c.a.state ∧
      Untouched c.a (view t.mem) (view u.mem) ∧
      ∀ n, (∀ j : Nat, 48 ≤ j → j < 256 → j % 8 = 0 →
        Arm64.Memory.read64 n (c.frame+word j) = (view u.mem).read64 (c.frame+word j)) →
        EndPacket c.a.q.finish c.frame n := by
  obtain ⟨valid,_,conn,cur,flags,live,ptr⟩ := e.geometry.endFrame cl
  obtain ⟨_,ix,_,_⟩ := valid.active (by rw [live];decide)
  have tr := startFrame (a:=c.a) (m:=(view t.mem)) c.frame (by rw [conn];exact saved)
  obtain ⟨a,ra,ha,ma,a0,a3,a4,a5⟩ := selectStream e h t0 t3 t4 slot saved
  change c.a.q.finish.live = 1#64 at live
  rw [← ptr,← conn,← live] at ma
  have ta := (remember e (remember e (remember e tr 64 (StreamKill.slot c.a.q.finish.kill) (by decide) (by decide) (by decide)) 240 (word c.a.q.finish.connection) (by decide) (by decide) (by decide)) 248 (c.a.q.finish.live) (by decide) (by decide) (by decide)).move ma
  obtain ⟨b,rb,hb,mb,b0,b3,b4,b5,b6⟩ := setHandle e ha a0 a3 a4 a5
    data.header.fits (data.header.get ta.1) data.flags.fits (data.flags.get ta.1)
  rw [headerShift,← cur,ix] at mb
  have tb : Tracked c.a c.frame (view t.mem) (view b.mem) (fixed c.a.q.finish) :=
    (remember e (remember e ta 224 (c.a.q.finish.kill.handle) (by decide) (by decide) (by decide)) 232 (7) (by decide) (by decide) (by decide)).move mb
  have transfer {w : Nat → Option Word} {v n : Arm64.Memory} (tr : Tracked c.a c.frame (view t.mem) v w)
      (eq : ∀ j : Nat, 48 ≤ j → j < 256 → j % 8 = 0 →
        n.read64 (c.frame+word j) = v.read64 (c.frame+word j)) : Tracked c.a c.frame n n w := by
    refine ⟨fun _ _ => rfl,?_⟩
    intro j x hx
    obtain ⟨lo,hi,al,read⟩ := tr.2 j x hx
    exact ⟨lo,hi,al,(eq j lo hi al).trans read⟩
  by_cases fin : signal c.a.q = 4
  · obtain ⟨u,ru,hu,mu,u0⟩ := skipReleaseYes e hb b6 fin
    have no : ¬MuxEndFrame.matched c.a.q.finish := by
      unfold MuxEndFrame.matched
      rw [flags,fin]
      exact fun bad => bad.2 rfl
    simp only [formEvents,if_pos fin]
    exact ⟨u,((ra.append rb).append ru),hu,u0.trans b0,(tb.move mu).1,
      fun _ eq => ready (transfer (tb.move mu) eq) no⟩
  · obtain ⟨g,rg,hg,mg,g0,g3,g4,g5⟩ := skipReleaseNo e hb b6 fin
    have hit : MuxEndFrame.matched c.a.q.finish := by
      have eight : signal c.a.q = 8 := by
        unfold signal at fin ⊢
        split at fin
        · exact False.elim (fin rfl)
        next h => rw [if_neg h]
      unfold MuxEndFrame.matched
      rw [live,flags,eight]
      decide
    obtain ⟨d,rd,hd,td,d0,d3⟩ := fillRelease e cl data hit hg (tb.move mg)
      (g0.trans b0) (g4.trans b4) (g3.trans b3) (g5.trans b5)
    obtain ⟨l,rl,hl,tl,l0,l3,l5⟩ := putPrev e (data.release hit) hd td d0 d3
    obtain ⟨r,rr,hr,tr',r0,r3⟩ := putNext e (data.release hit) hl tl l0 l3 l5
    obtain ⟨u,ru,hu,tu,u0⟩ := putPeer e (data.release hit) hr tr' r0 r3
    simp only [formEvents,if_neg fin]
    exact ⟨u,((((((ra.append rb).append rg).append rd).append rl).append rr).append ru),hu,u0,tu.1,
      fun _ eq => completePacket (transfer tu eq) valid⟩

end Libp2p.MplexFrame.X86_64
