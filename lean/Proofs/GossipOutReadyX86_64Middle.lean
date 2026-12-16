import Proofs.GossipOutReadyX86_64Flags
import Proofs.GSSendExtX86_64Equal
namespace Libp2p.GossipOutReady.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Entry} {xs : List Entry}
theorem sent (d : Word) (g : GSSendSub.Request)
    (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (m : t.mem = s.mem) (sp : t.regs.rsp = s.regs.rsp) :
    GSSendSub.X86_64.result d t g = GSSendSub.X86_64.result d s g := by
  simp only [GSSendSub.reference,GSSendSub.X86_64.result,GSSendSub.X86_64.spills,
    GSSendSub.X86_64.reserve,GSSendSub.X86_64.publish,GSSendSub.X86_64.frame,
    GSSendSub.X86_64.slot,p,a,m,sp]


theorem footprint (x : GSSendSub.Request) (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (sp : t.regs.rsp = s.regs.rsp) : GSSendSub.X86_64.footprint t x = GSSendSub.X86_64.footprint s x := by
  funext z
  simp only [GSSendSub.X86_64.footprint,GSSendSub.X86_64.owned,
    GSSendSub.X86_64.localBytes,GSSendSub.X86_64.innerBytes,GSSendSub.X86_64.frame,
    GSSendSub.X86_64.requestBytes,GSSendSub.X86_64.stateBytes,p,a,sp]

theorem compose (regs : Kept s t) (saved : GSSendSub.X86_64.Kept t u) : Kept s u := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := saved
  exact ⟨h0.trans k0,h1.trans k1,h2.trans k2,h3.trans k3,h4.trans k4,h5.trans k5,h6.trans k6,h7.trans k7,h8.trans k8,h9.trans k9,h10.trans k10⟩


theorem extSent (d : Word) (g : GSSendExt.Request)
    (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (m : t.mem = s.mem) (sp : t.regs.rsp = s.regs.rsp) :
    GSSendExt.X86_64.result d t g = GSSendExt.X86_64.result d s g := by
  simp only [GSSendExt.reference,GSSendExt.X86_64.result,GSSendExt.X86_64.spills,
    GSSendExt.X86_64.reserve,GSSendExt.X86_64.publish,GSSendExt.X86_64.frame,
    GSSendExt.X86_64.slot,p,a,m,sp]


theorem extFootprint (x : GSSendExt.Request) (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (sp : t.regs.rsp = s.regs.rsp) : GSSendExt.X86_64.footprint t x = GSSendExt.X86_64.footprint s x := by
  funext z
  simp only [GSSendExt.X86_64.footprint,GSSendExt.X86_64.owned,
    GSSendExt.X86_64.localBytes,GSSendExt.X86_64.innerBytes,GSSendExt.X86_64.frame,
    GSSendExt.X86_64.requestBytes,GSSendExt.X86_64.stateBytes,p,a,sp]

theorem extCompose (regs : Kept s t) (saved : GSSendExt.X86_64.Kept t u) : Kept s u := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := saved
  exact ⟨h0.trans k0,h1.trans k1,h2.trans k2,h3.trans k3,h4.trans k4,h5.trans k5,h6.trans k6,h7.trans k7,h8.trans k8,h9.trans k9,h10.trans k10⟩


theorem checkedEq (s : Cpu) (a : Word) (x : Entry) (xs : List Entry) (m : Mem) :
    prepared s a x xs m = checked s a x xs m := by
  simp [prepared,checked,prepare,poke,word]

theorem returned (e : Boundary r b s q) {a : Word} (z : Saved s q m)
    (member : x ∈ q.rows)
    (h : Stable (GSSendSub.X86_64.footprint (nested s) x.sub) (save b s (checked s a x xs m)) n) :
    Saved s q n ∧ peek n (frame s+word 24) = a+456 ∧ peek n (frame s+word 32) = word xs.length := by
  obtain ⟨st,pos,num⟩ := savedPrepare z a x xs
  rw [checkedEq] at st pos num
  obtain ⟨d,_,other⟩ := savedCall st b
  have keep (i : Nat) (hi : i+8 ≤ 48) :
      peek n (frame s+word i) = peek (save b s (checked s a x xs m)) (frame s+word i) :=
    kept h (fun _ hy w => e.reserved _ (asRegion.mp (subrange i hi hy)) (.inr (.inr ⟨x,member,w⟩)))
  exact ⟨⟨thenWrite d.stable (widen h (fun _ w => .inr (.inr (.inr ⟨x,member,w⟩)))),
    (keep 8 (by decide)).trans d.state,(keep 16 (by decide)).trans d.request⟩,
    (keep 24 (by decide)).trans ((other 24 (by decide) (by decide)).trans pos),
    (keep 32 (by decide)).trans ((other 32 (by decide) (by decide)).trans num)⟩

end Libp2p.GossipOutReady.X86_64
