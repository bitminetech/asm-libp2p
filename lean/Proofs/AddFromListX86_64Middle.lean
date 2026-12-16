import Proofs.AddFromListX86_64Memory
namespace Libp2p.AddFromList.X86_64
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
private theorem sendEq (d : Word) (g : GSSendGraft.Request)
    (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (m : t.mem = s.mem) (sp : t.regs.rsp = s.regs.rsp) :
    GSSendGraft.X86_64.result d t g = GSSendGraft.X86_64.result d s g := by
  simp only [GSSendGraft.reference,GSSendGraft.X86_64.result,GSSendGraft.X86_64.spills,
    GSSendGraft.X86_64.reserve,GSSendGraft.X86_64.publish,GSSendGraft.X86_64.frame,
    GSSendGraft.X86_64.slot,p,a,m,sp]


theorem sent (d : Word) (x : Entry)
    (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (m : t.mem = s.mem) (sp : t.regs.rsp = s.regs.rsp) :
    MeshAdd.X86_64.result d t x = MeshAdd.X86_64.result d s x := by
  simp only [MeshAdd.X86_64.result,MeshAdd.reference,MeshAdd.X86_64.send,
    MeshAdd.X86_64.save,MeshAdd.X86_64.frame,p,a,m,sp]
  exact sendEq _ _ p a rfl (congrArg (fun v : Word => v-16) sp)

theorem footprint (x : Entry) (p : t.regs.rdi = s.regs.rdi) (a : t.regs.rsi = s.regs.rsi)
    (sp : t.regs.rsp = s.regs.rsp) : MeshAdd.X86_64.owned t x = MeshAdd.X86_64.owned s x := by
  funext z
  simp only [MeshAdd.X86_64.owned,MeshAdd.X86_64.edits,MeshAdd.X86_64.frame,
    MeshAdd.X86_64.nested,GSSendGraft.X86_64.footprint,GSSendGraft.X86_64.owned,
    GSSendGraft.X86_64.localBytes,GSSendGraft.X86_64.innerBytes,GSSendGraft.X86_64.frame,
    GSSendGraft.X86_64.requestBytes,GSSendGraft.X86_64.stateBytes,
    Cpu.setReg,Regs.set,Value.writeView,p,a,sp]
  rfl

theorem compose (regs : Kept s t) (saved : MeshAdd.X86_64.Kept t u) : Kept s u := by
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := regs
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := saved
  exact ⟨h0.trans k0,h1.trans k1,h2.trans k2,h3.trans k3,h4.trans k4,h5.trans k5,h6.trans k6,h7.trans k7,h8.trans k8,h9.trans k9,h10.trans k10⟩


theorem returned (e : Boundary r b s q) {a : Word} (z : Saved s q m)
    (member : x ∈ q.rows)
    (h : Stable (MeshAdd.X86_64.owned (nested s) x) (save b s (prepared s a x xs m)) n) :
    Saved s q n ∧ peek n (frame s+word 24) = a+4 ∧ peek n (frame s+word 32) = word xs.length := by
  obtain ⟨st,pos,num⟩ := savedPrepare z a x xs
  obtain ⟨d,_,other⟩ := savedCall st b
  have keep (i : Nat) (hi : i+8 ≤ 48) :
      peek n (frame s+word i) = peek (save b s (prepared s a x xs m)) (frame s+word i) :=
    kept h (fun _ hy w => e.reserved _ (asRegion.mp (subrange i hi hy)) ⟨x,member,w⟩)
  exact ⟨⟨thenWrite d.stable (widen h (fun _ w => .inr ⟨x,member,w⟩)),
    (keep 8 (by decide)).trans d.state,(keep 16 (by decide)).trans d.request⟩,
    (keep 24 (by decide)).trans ((other 24 (by decide) (by decide)).trans pos),
    (keep 32 (by decide)).trans ((other 32 (by decide) (by decide)).trans num)⟩

end Libp2p.AddFromList.X86_64
