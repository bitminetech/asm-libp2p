import Proofs.ChunkTakeX86_64Call

namespace Libp2p.ChunkTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}

theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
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

theorem leaf_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : HeapFree.X86_64.Segment r b s xs t) (g : HeapFree.X86_64.Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)


theorem finish (e : Boundary r b s q) (a : Done b s t q) :
    ∃ f, Segment r b t (afterCall b s) f ∧ Preserved s f ∧ f.regs.rax = 0#64 ∧
      f.mem = result b s q ∧ Footprint s f q := by
  have st := a.footprint
  have im := loaded e st
  have readRet := st.read (p := s.regs.rsp) (fun _ j z => (e.separate _ z).2.2.2.1 j)
  have can := e.canonicalRet
  simp only [ret] at can
  have sp : slot s + 8#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  have stack := a.stack
  have pc := a.pc
  have live := a.live
  have status := a.zero
  let path : List (Fin 44) := [42,43]
  have proof : Located b t path ∧ trace t path = afterCall b s ∧ Preserved s (roll t path) ∧
      (roll t path).regs.rax = 0#64 ∧ (roll t path).mem = t.mem := by
    simp [path,afterCall,Preserved,roll,trace,Located,offsets,effect,plus,store,load,
      observationAt,instructions,sites,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
      Value.writeView,BitVec.add_assoc,sp,stack,pc,live,im,readRet,ret,can,status]
    exact a.regs
  have run := proof.1.run e.code (by rw [proof.2.1]; simp [afterCall,permits,e.readReturn])
  obtain ⟨pres,x,m⟩ := proof.2.2
  refine ⟨_,proof.2.1 ▸ run,pres,x,?_,?_⟩
  · exact m.trans a.memory
  unfold Footprint; rw [m]; exact st

end Libp2p.ChunkTake.X86_64
