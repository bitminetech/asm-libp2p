import Proofs.RandomBelowARM64Verified
import Requirements.RandomBelowARM64Equal

namespace Libp2p.RandomBelow.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d ρ : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



variable {u v : State}

theorem Segment.lower {q i n} (h : Segment b d q i s n t) : i ≤ n := by
  induction h with
  | start => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le.step ih

theorem Segment.unique {q i n} (h : Segment b d q i s n t) (g : Segment b d q i s n u) :
    t = u := by
  induction h generalizing u with
  | start =>
    cases g with
    | start => rfl
    | snoc prev _ => have := prev.lower; omega
  | snoc prev _ ih =>
    cases g with
    | start => have := prev.lower; omega
    | snoc first _ => rw [ih first]


theorem Rounds.unique {q k} (h : Rounds b d q s k t) (g : Rounds b d q s k u) :
    t = u := by
  induction h generalizing u with
  | start => cases g; rfl
  | next _ step ih =>
    cases g with
    | next prev other =>
      obtain rfl := ih prev
      exact step.unique other

theorem Run.unique {x y z} (h : Run b d ρ s u v t) (g : Run b d ρ s x y z) :
    u = x ∧ v = y ∧ t = z := by
  obtain rfl := h.1.unique g.1
  obtain ⟨_,⟨_,_,left⟩,_,_,l₁,l₂,l₃⟩ := h
  obtain ⟨_,⟨_,_,right⟩,_,_,r₁,r₂,r₃⟩ := g
  obtain rfl := (left.unique right).2.2
  obtain rfl := l₁.unique r₁
  obtain rfl := l₂.unique r₂
  exact ⟨rfl,rfl,l₃.unique r₃⟩

theorem consequences (e : Entry b d ρ s) (run : Run b d ρ s u v t) :
    Ready b d ρ s u ∧ RandomBlock.ARM64.Entry (draw b d) ρ u ∧ ABI s t := by
  obtain ⟨_,_,_,exec,safe,ready,_,abi,_⟩ := verified e
  obtain ⟨rfl,rfl,rfl⟩ := exec.unique run
  exact ⟨ready,safe.1,abi⟩

theorem publicTrace : PublicTraceClaim := by
  intro b d ρ s r e f same link u v t x y z run other
  obtain ⟨p,ea,ha⟩ := consequences e run
  obtain ⟨o,ec,hc⟩ := consequences f other
  have eq : buffers b d ρ s = buffers b d ρ r := by
    have slot : s.readReg64 .x1 = r.readReg64 .x1 := same.2.1
    have drbg : s.readReg64 .x0 = r.readReg64 .x0 := same.2.2
    have sp : s.sp - 64 = r.sp - 64 := same.1
    unfold buffers
    rw [sp,slot,drbg]
  refine ⟨by intro j;rw [eq],ha.2.2.2.1.trans (link.trans hc.2.2.2.1.symm),?_⟩
  have ctx : RandomBlock.SamePlacement (RandomBlock.ARM64.buffers (draw b d) ρ u)
      (RandomBlock.ARM64.buffers (draw b d) ρ x) := by
    rw [p.layout,o.layout,eq]
    exact ⟨rfl,rfl,rfl⟩
  intro h i h' i' left right
  exact (RandomBlock.ARM64.publicTrace _ _ _ _ ea ec ctx (p.link.trans o.link.symm)
    h i v h' i' y left right).2.2

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    refine ⟨RandomBlock.conformance,?_⟩
    intro b d ρ s e
    obtain ⟨u,v,t,r,_,_,ok,_⟩ := verified e
    exact ⟨u,v,t,r,ok⟩
  have abi : ABIClaim := by
    intro b d ρ s e
    obtain ⟨u,v,t,r,_,_,_,h,_⟩ := verified e
    exact ⟨u,v,t,r,h⟩
  have frame : Footprint := by
    intro b d ρ s e
    obtain ⟨u,v,t,r,_,_,_,_,h⟩ := verified e
    exact ⟨u,v,t,r,h⟩
  have mem : MemoryClaim := by
    refine ⟨RandomBlock.ARM64.equal,?_,frame⟩
    intro b d ρ s e
    obtain ⟨u,v,t,r,ok,_⟩ := verified e
    exact ⟨u,v,t,r,ok⟩
  refine ⟨ref,abi,mem,?_,⟨frame,mem⟩,publicTrace,⟨ref,frame,publicTrace⟩,
    ⟨fun _ => rfl,Crypto.ARM64.NativeRequirements.timing,publicTrace⟩,⟨frame,abi,mem⟩⟩
  intro b d ρ s e
  obtain ⟨u,v,t,r,_⟩ := verified e
  exact ⟨u,v,t,r,fun _ _ _ h => Run.unique h r⟩

end Libp2p.RandomBelow.ARM64
