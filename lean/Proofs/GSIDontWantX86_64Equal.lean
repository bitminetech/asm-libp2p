import Requirements.GSIDontWantX86_64Equal
import Proofs.GSIDontWantX86_64Loop
namespace Libp2p.GSIDontWant.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


variable {cur cell count : Word} {x : Entry} {n : Nat}
theorem unique {ks : List Block} {v : Cpu}
    (h : Chain r b s t u ks) (g : Chain r b s t v ks) : u = v := by
  induction ks generalizing t with
  | nil => rw [Chain] at h g; exact h.symm.trans g
  | cons k ks ih =>
    obtain ⟨y,a,ys⟩ := h
    obtain ⟨z,d,zs⟩ := g
    have same : y = z := by
      cases k with
      | code cur cell path => exact segment_unique a d rfl
      | transmit x => exact GSSendIds.X86_64.unique a.2.2.2.2 d.2.2.2.2
    subst z
    exact ih ys zs

theorem observations {ks : List Block} {s' t' u' : Cpu}
    (state : ptr s = ptr s') (input : arg s = arg s') (stack : s.regs.rsp = s'.regs.rsp)
    (h : Chain r b s t u ks) (g : Chain r b s' t' u' ks) :
    ∃ records, Observed r b s t u ks records ∧ Observed r b s' t' u' ks records ∧
      (records.map List.length).sum ≤ (ks.map budget).sum := by
  induction ks generalizing t t' with
  | nil => exact ⟨[],⟨h,rfl⟩,⟨g,rfl⟩,Nat.le_refl _⟩
  | cons k ks ih =>
    obtain ⟨y,a,ys⟩ := h
    obtain ⟨z,d,zs⟩ := g
    obtain ⟨rs,l,j,len⟩ := ih ys zs
    have same : report b s t k = report b s' t' k ∧ (report b s t k).length ≤ budget k := by
      cases k with
      | code cur cell path =>
        constructor
        · have frameEq : frame s = frame s' := by rw [frame,frame,stack]
          simp [report,event,frameEq,state,input,stack,link]
        · simp [report,budget]
      | transmit x =>
        obtain ⟨p,v,sp,entry,run⟩ := a
        obtain ⟨p',v',sp',_⟩ := d
        have eq := p.trans (state.trans p'.symm)
        have fp : t.regs.rsp = t'.regs.rsp := by rw [sp,sp',link,link,frame,frame,stack]
        exact ⟨GSSendIds.X86_64.traceEq _ _ eq (v.trans ((congrArg (· + 48) input).trans v'.symm)) fp eq,
          GSSendIds.X86_64.bound entry.valid run⟩
    exact ⟨_::rs,⟨y,rs,a,rfl,l⟩,⟨z,rs,d,congrArg (· :: rs) same.1,j⟩,Nat.add_le_add same.2 len⟩

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q e f p i sp
  obtain ⟨x,l,_⟩ := verified e
  obtain ⟨y,r',_⟩ := verified f
  obtain ⟨rs,l',r'',_⟩ := observations p i sp l r'
  exact ⟨x,y,rs,l,r',l',r''⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨t,run,_,_,_,_,safe⟩ := verified e
    exact ⟨t,run,safe,GSSendIds.X86_64.equal⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨t,run,abi,status,mods,ok,_⟩ := verified e
    exact ⟨t,run,abi,status,mods,ok⟩
  have ref : ReferenceClaim := by
    intro r b s q e
    obtain ⟨t,run,_,status,mods,ok,_⟩ := verified e
    exact ⟨t,run,status,mods,ok⟩
  refine ⟨ref,?_,mem,?_,⟨mem,effects⟩,publicTrace,ref,
    ⟨by decide +kernel,GSSendIds.X86_64.equal.timing,publicTrace⟩,effects⟩
  · intro r b s q e
    obtain ⟨t,run,abi,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro r b s q e
    obtain ⟨t,run,_⟩ := verified e
    obtain ⟨rs,seen,_,limit⟩ := observations rfl rfl rfl run run
    exact ⟨t,run,fun _ other => unique other run,rs,seen,limit⟩

end Libp2p.GSIDontWant.X86_64
