import Proofs.RandomBlockRISCV64Verified

noncomputable section
namespace Libp2p.RandomBlock.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}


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
theorem Run.unique {x g y j z k} (h : Run b d s m u a v c t n) (other : Run b d s m x g y j z k) :
    u = x ∧ a = g ∧ v = y ∧ c = j ∧ t = z ∧ n = k := by
  obtain ⟨rfl,rfl⟩ := h.1.unique other.1
  obtain rfl := Option.some.inj (h.2.1.symm.trans other.2.1)
  obtain rfl := (EStateM.Result.ok.inj (h.2.2.1.symm.trans other.2.2.1)).2
  exact ⟨rfl,rfl,rfl,rfl,h.2.2.2.unique other.2.2.2⟩

theorem consequences (e : Entry b d s m) (run : Run b d s m u a v c t n) :
    Ready b d s u ∧ SailEntry (sha b d) u a (msg s) 64 ∧ ABI s t m n := by
  obtain ⟨_,_,_,_,_,_,exec,safe,ready,_,abi,_⟩ := verified e
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := exec.unique run
  exact ⟨ready,safe.1,abi⟩

theorem publicTrace : PublicTraceClaim := by
  intro b d s r m l e f same link u a v c t n x g y j z k run other
  obtain ⟨left,ea,ha⟩ := consequences e run
  obtain ⟨right,ec,hc⟩ := consequences f other
  have dst : s.reg 11 = r.reg 11 := same.1
  have sp := same.2.2
  have eq : buffers b d s = buffers b d r := by
    have drbg : s.reg 10 = r.reg 10 := same.2.1
    change s.reg 2 - 80 = r.reg 2 - 80 at sp
    unfold buffers
    rw [sp,dst,drbg]
  have ctx : SamePublicCall u x (msg s) (msg r) := by
    refine ⟨⟨left.pc.trans right.pc.symm,?_⟩,(msg_size s).trans (msg_size r).symm,?_⟩
    · intro idx hi
      simp [publicRegs,entryPublicRegs] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact (reg_zero _).trans (reg_zero _).symm
      · exact left.link.trans right.link.symm
      · exact left.sp.trans (sp.trans right.sp.symm)
      · exact left.ptr.trans (sp.trans right.ptr.symm)
      · exact left.dst.trans (dst.trans right.dst.symm)
    · unfold inputPayload
      rw [left.ptr,right.ptr,left.packed.start,right.packed.start,sp]
  refine ⟨fun _ => by rw [eq],ha.2.2.1.trans (link.trans hc.2.2.1.symm),ctx,?_⟩
  have trace := caller_public_trace _ _ _ _ _ _ _ ea.caller ec.caller ctx
  rw [msg_size,msg_size] at trace
  exact trace

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    refine ⟨conformance,?_⟩
    intro b d s m e
    obtain ⟨u,a,v,c,t,n,r,_,_,ok,_⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,ok⟩
  have abi : ABIClaim := by
    intro b d s m e
    obtain ⟨u,a,v,c,t,n,r,_,_,_,h,_⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,h⟩
  have frame : Footprint := by
    intro b d s m e
    obtain ⟨u,a,v,c,t,n,r,_,_,_,_,h⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,h⟩
  have mem : MemoryClaim := by
    refine ⟨modeled_baseline,?_,frame⟩
    intro b d s m e
    obtain ⟨u,a,v,c,t,n,r,ok,_⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,ok⟩
  refine ⟨ref,abi,mem,?_,⟨frame,mem⟩,publicTrace,⟨ref,frame,publicTrace⟩,
    ⟨?_,modeled_baseline.instructionTiming,publicTrace⟩,⟨frame,abi,mem⟩⟩
  · intro b d s m e
    obtain ⟨u,a,v,c,t,n,r,_⟩ := verified e
    exact ⟨u,a,v,c,t,n,r,fun _ _ _ _ _ _ h => Run.unique h r⟩
  · intro d i
    interval_cases i <;> rfl

end Libp2p.RandomBlock.RISCV64
