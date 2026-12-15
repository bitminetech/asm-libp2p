import Proofs.ConnOutX86_64Prepare

namespace Libp2p.ConnOut.X86_64
open X86 hiding Region
open MsPut.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

private theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)

theorem unique {x : Cpu} (h : Run r b s t q) (g : Run r b s x q) : t = x := by
  obtain ⟨a,u,c,v,h₁,ms,h₂,h₃,_,h₄,h₅⟩ := h
  obtain ⟨a',u',c',v',g₁,_,g₂,g₃,_,g₄,g₅⟩ := g
  cases segment_unique h₁ g₁ rfl
  cases msUnique ms h₂ g₂
  cases segment_unique h₃ g₃ rfl
  cases noiseUnique h₄ g₄
  exact segment_unique h₅ g₅ rfl

theorem finish (e : Boundary r b s q) (h : Done b s t q) :
    ∃ f, Segment r b t (restore b s) f ∧ Preserved s f ∧ f.regs.rax = status q ∧
      f.mem = expected b s q ∧ Footprint s f q := by
  have st : Stable (changed s q) s.mem t.mem := h.memory.symm ▸ mainStable e.valid (finalChanges e.valid s)
  have im := loaded e st (fun _ => ordinary e.valid)
  have ret := st.read (p := s.regs.rsp)
    (fun _ j z => (e.separate _ (ordinary e.valid z)).2.2.2.2.2 j)
  have can := e.canonicalRet
  simp only [link] at can
  have sp : frame s + 168#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  let path : List (Fin 26) := [24,25]
  have proof : Located b t path ∧ trace t path = restore b s ∧ Preserved s (roll t path) ∧
      (roll t path).regs.rax = status q ∧ (roll t path).mem = t.mem := by
    simp [path,restore,Preserved,roll,trace,Located,offsets,effect,effectWith,store,load,
      observationAt,instructions,sites,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
      Value.writeView,BitVec.add_assoc,sp,h.stack,h.pc,h.live,im,ret,link,can,h.result]
    exact h.regs
  have run := proof.1.run e.code (by rw [proof.2.1]; simp [restore,permits,e.readReturn])
  obtain ⟨abi,x,m⟩ := proof.2.2
  refine ⟨_,proof.2.1 ▸ run,abi,x,m.trans h.memory,?_⟩
  unfold Footprint;rw [m];exact st

end Libp2p.ConnOut.X86_64
