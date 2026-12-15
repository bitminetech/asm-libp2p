import Proofs.ConnFreeX86_64Call

namespace Libp2p.ConnFree.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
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

private theorem leaf_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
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


theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨x,y,l,_,_,_,_,_,m,n⟩ := h
  obtain ⟨x',y',l',_,_,_,_,_,m',n'⟩ := g
  cases segment_unique l l' rfl
  cases leaf_unique m m' rfl
  exact segment_unique n n' rfl

theorem bound (run : Run r b s t q) : (events b s q).length ≤ 944 := by
  obtain ⟨x,_,_,e,pt,ar,sp,_⟩ := run
  have lim := HeapFree.X86_64.bound e
  rw [HeapFree.X86_64.events,pt,ar,sp] at lim
  simp only [events,List.length_append,show (before b s q).length = 12 from rfl,
    show (afterCall b s).length = 2 from rfl,middle]
  omega

theorem finish (e : Boundary r b s q) (a : Args b s u q) (abi : HeapFree.X86_64.Preserved u t)
    (zero : t.regs.rax = 0#64) (mem : t.mem = HeapFree.X86_64.result u q.heap)
    (foot : HeapFree.X86_64.Footprint u t q.heap) :
    ∃ f, Segment r b t (afterCall b s) f ∧ Preserved s f ∧ f.regs.rax = 0#64 ∧
      f.mem = result b s q ∧ Footprint s f q := by
  have st : Stable (owned s q) s.mem t.mem := by
    intro x hx
    refine (foot x ?_).trans ?_
    · rintro ⟨i,si,h⟩
      rw [a.state] at h
      exact hx (.inr (wordInside si h))
    rw [a.memory]
    exact savedOk _ _ _ _ (fun h => hx (withinAll e.valid _ h))
  have im : ImageLoaded b t.mem := by
    unfold ImageLoaded
    rw [←e.codeImage]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact st _ (fun h => (e.separate _ h).1 ⟨i,List.mem_range.mp hi,rfl⟩)
  have readRet := st.read (p := s.regs.rsp) (fun _ j z => (e.separate _ z).2.2.2.1 j)
  have can := e.canonicalRet
  simp only [ret] at can
  have sp : slot s + 8#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  have stack : t.regs.rsp = slot s := by rw [abi.2.2.1,a.stack,slotEq]
  have pc : t.rip = b+65 := abi.2.1.trans (target a)
  have live := abi.2.2.2
  let path : List (Fin 14) := [12,13]
  have proof : Located b t path ∧ trace t path = afterCall b s ∧ Preserved s (roll t path) ∧
      (roll t path).regs.rax = 0#64 ∧ (roll t path).mem = t.mem := by
    simp [path,afterCall,Preserved,roll,trace,Located,offsets,effect,store,load,
      observationAt,instructions,sites,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,
      Value.writeView,BitVec.add_assoc,sp,stack,pc,live,im,readRet,ret,can,zero]
    exact keptTrans a.regs abi.1
  have run := proof.1.run e.code (by rw [proof.2.1]; simp [afterCall,permits,e.readReturn])
  obtain ⟨pres,x,m⟩ := proof.2.2
  refine ⟨_,proof.2.1 ▸ run,pres,x,?_,?_⟩
  · rw [m,mem,HeapFree.X86_64.result,a.state,a.memory]
    unfold result reference saved marshalled counted debit cleared
    rfl
  unfold Footprint; rw [m]; exact st

end Libp2p.ConnFree.X86_64
