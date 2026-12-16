import Proofs.GSAnnounceX86_64Memory
namespace Libp2p.GSAnnounce.X86_64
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


theorem footprint (x : Entry) (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (sp : t.regs.rsp = s.regs.rsp) : GSSendSub.X86_64.footprint t x = GSSendSub.X86_64.footprint s x := by
  funext z
  simp only [GSSendSub.X86_64.footprint,GSSendSub.X86_64.owned,
    GSSendSub.X86_64.localBytes,GSSendSub.X86_64.innerBytes,GSSendSub.X86_64.frame,
    GSSendSub.X86_64.requestBytes,GSSendSub.X86_64.stateBytes,p,a,sp]

theorem compose (regs : Kept s t) (saved : GSSendSub.X86_64.Kept t u) : Kept s u := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := saved
  exact ⟨h0.trans k0,h1.trans k1,h2.trans k2,h3.trans k3,h4.trans k4,h5.trans k5,h6.trans k6,h7.trans k7,h8.trans k8,h9.trans k9,h10.trans k10⟩


theorem probed (z : Saved s q m) (b a : Word) (x : Entry) (xs : List Entry) :
    Saved s q (checked b s a x xs m) ∧
    peek (checked b s a x xs m) (frame s+word 24) = a+184 ∧
    peek (checked b s a x xs m) (frame s+word 32) = word xs.length ∧
    peek (checked b s a x xs m) (frame s+word 48) = decision x := by
  obtain ⟨st,pos,num⟩ := savedPrepare z a x xs
  obtain ⟨d,_,other⟩ := savedProbe st b
  let v := saveProbe b s (prepared s a x xs m)
  change Saved s q (poke v (frame s+word 48) (decision x)) ∧
    peek (poke v (frame s+word 48) (decision x)) (frame s+word 24) = _ ∧
    peek (poke v (frame s+word 48) (decision x)) (frame s+word 32) = _ ∧
    peek (poke v (frame s+word 48) (decision x)) (frame s+word 48) = _
  have p := (other 24 (by decide) (by decide)).trans pos
  have c := (other 32 (by decide) (by decide)).trans num
  refine ⟨⟨packed d.stable 48 (decision x) (by decide),?_,?_⟩,?_,?_,?_⟩
  all_goals simp (disch := decide) only [v,peek_self,peek_other,d.state,d.request,p,c]

theorem returned (e : Boundary r b s q) {a : Word} (z : Saved s q m)
    (member : x ∈ q.rows)
    (h : Stable (GSSendSub.X86_64.footprint (nested s) x) (save b s (checked b s a x xs m)) n) :
    Saved s q n ∧ peek n (frame s+word 24) = a+184 ∧ peek n (frame s+word 32) = word xs.length := by
  obtain ⟨st,pos,num,_⟩ := probed z b a x xs
  obtain ⟨d,_,other⟩ := savedCall st b
  have keep (i : Nat) (hi : i+8 ≤ 48) :
      peek n (frame s+word i) = peek (save b s (checked b s a x xs m)) (frame s+word i) :=
    kept h (fun _ hy w => e.reserved _ (asRegion.mp (subrange i hi hy)) ⟨x,member,w⟩)
  exact ⟨⟨thenWrite d.stable (widen h (fun _ w => .inr ⟨x,member,w⟩)),
    (keep 8 (by decide)).trans d.state,(keep 16 (by decide)).trans d.request⟩,
    (keep 24 (by decide)).trans ((other 24 (by decide) (by decide)).trans pos),
    (keep 32 (by decide)).trans ((other 32 (by decide) (by decide)).trans num)⟩

end Libp2p.GSAnnounce.X86_64
