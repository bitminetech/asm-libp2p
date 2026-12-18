import Proofs.RandomBlockARM64Verified
import Requirements.RandomBlockARM64Equal

namespace Libp2p.RandomBlock.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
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

theorem Run.unique {x y z : State} (h : Run b d s u v t) (g : Run b d s x y z) :
    u = x ∧ v = y ∧ t = z := by
  obtain rfl := h.1.unique g.1
  obtain rfl := Option.some.inj (h.2.1.symm.trans g.2.1)
  exact ⟨rfl,rfl,h.2.2.unique g.2.2⟩

theorem consequences (e : Entry b d s) (run : Run b d s u v t) :
    Ready b d s u ∧ CallerEntry (sha b d) u (msg s) 64 ∧ ABI s t := by
  obtain ⟨_,_,_,exec,safe,ready,_,abi,_⟩ := verified e
  obtain ⟨rfl,rfl,rfl⟩ := exec.unique run
  exact ⟨ready,safe.1,abi⟩

theorem publicTrace : PublicTraceClaim := by
  intro b d s r e f same link u v t x y z run other
  obtain ⟨a,ea,ha⟩ := consequences e run
  obtain ⟨c,ec,hc⟩ := consequences f other
  have dst : s.readReg64 .x1 = r.readReg64 .x1 := same.1
  have sp := same.2.2
  refine ⟨?_,ha.2.2.2.1.trans (link.trans hc.2.2.2.1.symm),?_⟩
  · intro i
    have eq : buffers b d s = buffers b d r := by
      have drbg : s.readReg64 .x0 = r.readReg64 .x0 := same.2.1
      change s.sp - 80 = r.sp - 80 at sp
      unfold buffers
      rw [sp,dst,drbg]
    rw [eq]
  · intro p q left right
    have ctx : SamePublicCall u x := by
      refine ⟨a.ptr.trans (sp.trans c.ptr.symm),a.dst.trans (dst.trans c.dst.symm),
        a.sp.trans (sp.trans c.sp.symm),a.link.trans c.link.symm,?_⟩
      rw [a.ptr,c.ptr]
      exact a.packed.start.trans c.packed.start.symm
    exact (sha256_observations_equal _ _ _ _ _ (caller_entry_inputs _ _ _ _ ea)
      (caller_entry_inputs _ _ _ _ ec) ctx ((msg_size s).trans (msg_size r).symm) _ _ _ _
      (by rw [msg_size]; exact left) (by rw [msg_size]; exact right)).1

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    refine ⟨conformance,?_⟩
    intro b d s e
    obtain ⟨u,v,t,r,_,_,ok,_⟩ := verified e
    exact ⟨u,v,t,r,ok⟩
  have abi : ABIClaim := by
    intro b d s e
    obtain ⟨u,v,t,r,_,_,_,h,_⟩ := verified e
    exact ⟨u,v,t,r,h⟩
  have frame : Footprint := by
    intro b d s e
    obtain ⟨u,v,t,r,_,_,_,_,h⟩ := verified e
    exact ⟨u,v,t,r,h⟩
  have mem : MemoryClaim := by
    refine ⟨Crypto.ARM64.sha256.equal,?_,frame⟩
    intro b d s e
    obtain ⟨u,v,t,r,ok,_⟩ := verified e
    exact ⟨u,v,t,r,ok⟩
  refine ⟨ref,abi,mem,?_,⟨frame,mem⟩,publicTrace,⟨ref,frame,publicTrace⟩,
    ⟨fun _ => rfl,Crypto.ARM64.NativeRequirements.timing,publicTrace⟩,⟨frame,abi,mem⟩⟩
  intro b d s e
  obtain ⟨u,v,t,r,_⟩ := verified e
  exact ⟨u,v,t,r,fun _ _ _ h => Run.unique h r⟩

end Libp2p.RandomBlock.ARM64
