import Proofs.RandomBelowRISCV64Verified

noncomputable section
namespace Libp2p.RandomBelow.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d ρ : Relocation} {s t : CPU} {m n : Machine}


set_option maxRecDepth 16000
set_option maxHeartbeats 1250000

theorem Segment.lower {q i k} (h : Segment b d q i s m k t n) : i ≤ k := by
  induction h with
  | start => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le.step ih

theorem Segment.unique {q i k u a} (h : Segment b d q i s m k t n)
    (g : Segment b d q i s m k u a) : t = u ∧ n = a := by
  induction h generalizing u a with
  | start =>
    cases g with
    | start => exact ⟨rfl,rfl⟩
    | snoc prev _ => have := prev.lower; omega
  | snoc prev f ih =>
    cases g with
    | start => have := prev.lower; omega
    | snoc first p =>
      obtain ⟨rfl,rfl⟩ := ih first
      exact ⟨rfl,(EStateM.Result.ok.inj (f.step.symm.trans p.step)).2⟩

variable {u v : CPU} {a c : Machine}

theorem Rounds.unique {q k} (h : Rounds b d q s m k t n) (g : Rounds b d q s m k u a) :
    t = u ∧ n = a := by
  induction h generalizing u a with
  | start => cases g;exact ⟨rfl,rfl⟩
  | next _ step ih =>
    cases g with
    | next prev other =>
      obtain ⟨rfl,rfl⟩ := ih prev
      exact step.unique other

theorem Run.unique {x g y j z k} (h : Run b d ρ s m u a v c t n) (other : Run b d ρ s m x g y j z k) :
    u = x ∧ a = g ∧ v = y ∧ c = j ∧ t = z ∧ n = k := by
  obtain ⟨rfl,rfl⟩ := h.1.unique other.1
  obtain ⟨_,⟨_,_,_,_,left⟩,_,_,_,_,l₁,l₂,l₃⟩ := h
  obtain ⟨_,⟨_,_,_,_,right⟩,_,_,_,_,r₁,r₂,r₃⟩ := other
  obtain ⟨rfl,rfl⟩ := (left.unique right).2.2.2.2
  obtain ⟨rfl,rfl⟩ := l₁.unique r₁
  obtain ⟨rfl,rfl⟩ := l₂.unique r₂
  exact ⟨rfl,rfl,rfl,rfl,l₃.unique r₃⟩

theorem consequences (e : Entry b d ρ s m) (run : Run b d ρ s m u a v c t n) :
    Ready b d ρ s u ∧ RandomBlock.RISCV64.Entry (draw b d) ρ u a ∧ ABI s t m n := by
  obtain ⟨_,_,_,_,_,_,exec,safe,ready,_,abi,_⟩ := verified e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := exec.unique run
  exact ⟨ready,safe.1,abi⟩

theorem publicTrace : PublicTraceClaim := by
  intro b d ρ s r m l e f same link u a v c t n x g y j z k run other
  obtain ⟨p,ea,ha⟩ := consequences e run
  obtain ⟨o,ec,hc⟩ := consequences f other
  have eq : buffers b d ρ s = buffers b d ρ r := by
    have slot : s.reg 11 = r.reg 11 := same.2.1
    have drbg : s.reg 10 = r.reg 10 := same.2.2
    have sp : s.reg 2 - 48 = r.reg 2 - 48 := same.1
    unfold buffers
    rw [sp,slot,drbg]
  refine ⟨by intro j;rw [eq],ha.2.2.1.trans (link.trans hc.2.2.1.symm),?_⟩
  have ctx : RandomBlock.SamePlacement (RandomBlock.RISCV64.buffers (draw b d) ρ u)
      (RandomBlock.RISCV64.buffers (draw b d) ρ x) := by
    rw [p.layout,o.layout,eq]
    exact ⟨rfl,rfl,rfl⟩
  intro h p₁ i l₁ h' p₂ i' l₂ left right
  exact (RandomBlock.RISCV64.publicTrace _ _ _ _ _ _ ea ec ctx (p.link.trans o.link.symm)
    h p₁ i l₁ v c h' p₂ i' l₂ y j left right).2.2

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    refine ⟨RandomBlock.conformance,?_⟩
    intro b d ρ s m e
    obtain ⟨u,a,v,c,t,n,r,_,_,ok,_⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,ok⟩
  have abi : ABIClaim := by
    intro b d ρ s m e
    obtain ⟨u,a,v,c,t,n,r,_,_,_,h,_⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,h⟩
  have frame : Footprint := by
    intro b d ρ s m e
    obtain ⟨u,a,v,c,t,n,r,_,_,_,_,h⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,h⟩
  have mem : MemoryClaim := by
    refine ⟨RandomBlock.RISCV64.equal,?_,frame⟩
    intro b d ρ s m e
    obtain ⟨u,a,v,c,t,n,r,ok,_⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,ok⟩
  refine ⟨ref,abi,mem,?_,⟨frame,mem⟩,publicTrace,⟨ref,frame,publicTrace⟩,
    ⟨?_,modeled_baseline.instructionTiming,publicTrace⟩,⟨frame,abi,mem⟩⟩
  · intro b d ρ s m e
    obtain ⟨u,a,v,c,t,n,r,_⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,fun _ _ _ _ _ _ h => Run.unique h r⟩
  · intro d i
    interval_cases i <;> rfl

end Libp2p.RandomBelow.RISCV64
