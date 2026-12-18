import Proofs.RandomBlockX86_64Verified
import Requirements.RandomBlockX86_64Equal

namespace Libp2p.RandomBlock.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64 platformState savedReg sha256_data_within)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {b : Val} {d : Relocation} {s u v t : Cpu}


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

theorem Run.unique {x y z : Cpu} (h : Run b d s u v t) (g : Run b d s x y z) :
    u = x ∧ v = y ∧ t = z := by
  obtain rfl := h.1.unique g.1
  obtain rfl := Option.some.inj (h.2.1.symm.trans g.2.1)
  exact ⟨rfl,rfl,h.2.2.unique g.2.2⟩

theorem consequences (e : Entry b d s) (run : Run b d s u v t) :
    Ready b d s u ∧ ABI s t := by
  obtain ⟨_,_,_,exec,_,ready,_,abi,_⟩ := verified e
  obtain ⟨rfl,rfl,rfl⟩ := exec.unique run
  exact ⟨ready,abi⟩

theorem msg_off (s : Cpu) : (msg s).offset = 24 := rfl

theorem msg_size (s : Cpu) : (msg s).bytes.size = 40 := message_length _

theorem publicTrace : PublicTraceClaim := by
  intro b d s r e f same link u v t x y z run other
  obtain ⟨a,ha⟩ := consequences e run
  obtain ⟨c,hc⟩ := consequences f other
  have dst : s.regs.rsi = r.regs.rsi := same.1
  have sp := same.2.2
  refine ⟨?_,(@Crypto.X86_64.same_call_events (sha b d) u x (msg s) (msg r) ?_),ha.2.1.trans (link.trans hc.2.1.symm)⟩
  · intro i
    unfold touches
    rw [same.2.1,sp]
  · refine ⟨a.ptr.trans (sp.trans c.ptr.symm),a.dst.trans (dst.trans c.dst.symm),
      a.sp.trans ((congrArg (· - 8) sp).trans c.sp.symm),a.link.trans c.link.symm,
      (msg_off s).trans (msg_off r).symm,?_⟩
    exact (msg_size s).trans (msg_size r).symm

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
    refine ⟨Crypto.X86_64.sha256.equal,?_,frame⟩
    intro b d s e
    obtain ⟨u,v,t,r,ok,_⟩ := verified e
    exact ⟨u,v,t,r,ok⟩
  refine ⟨ref,abi,mem,?_,⟨frame,mem⟩,publicTrace,⟨ref,frame,publicTrace⟩,
    ⟨fun _ => rfl,Crypto.X86_64.NativeRequirements.timing,publicTrace⟩,⟨frame,abi,mem⟩⟩
  intro b d s e
  obtain ⟨u,v,t,r,_⟩ := verified e
  exact ⟨u,v,t,r,fun _ _ _ h => Run.unique h r⟩

end Libp2p.RandomBlock.X86_64
