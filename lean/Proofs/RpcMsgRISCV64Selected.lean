import Proofs.RpcMsgRISCV64Send
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem completeValid (e : Boundary c p s) (env : Environment c p s)
    (sel : selected c.a.q = some f) (valid : ¬ invalid c.a.q f)
    (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c p s t (c.base+548)) (state : t.regs.get? .x10 = some (c.a.state)) (safe : Untouched c.a (view p s) (view p t))
    (data : Contents c.a.q c.frame (view p t) pos f) (name : AtBytes (view p t) (c.frame+208) (topic c.a.q f)) (idx : (view p t).read64 (c.frame+464) = index c.a.q f) :
    ∃ xs u, Path c p es t (validPath c f) xs u ∧ Good c p s u := by
  obtain ⟨a,ra,ma,out⟩ := choice e h state safe
  have sa : Untouched c.a (view p s) (view p a) := by rw [ma];exact safe
  rw [validPath]
  cases found : free 0 c.a.q.heads with
  | none =>
    rw [found,Chosen] at out
    have zero : status c.a.q = 0 := by simp only [status,sel,if_neg valid,found]
    obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e out zero
      (by simp only [reference,sel,if_neg valid,found];exact sa)
    exact ⟨_,u,.next (t:=a) ra run,good⟩
  | some pair =>
    obtain ⟨j,seed⟩ := pair
    rw [found,Chosen] at out
    obtain ⟨w,rw0,sw,ready⟩ := reserve (pos:=pos) (f:=f) e j seed out.1 out.2.1 out.2.2.1 out.2.2.2 sa b lim
      (by rw [ma];exact data) (by rw [ma];exact name) (by rw [ma];exact idx)
    simp only [reservePath]
    by_cases ok : fits c.a.q f
    · rw [if_pos ok] at ready ⊢
      obtain ⟨xs,u,run,good⟩ := completeSend (es:=es) e
        (env.allocation _ sel valid (by rw [found];simp) ok) sel valid found ok b positive lim
        ready.1 ready.2.1 sw ready.2.2
      exact ⟨_,u,.next (t:=a) ra (.next (t:=w) rw0 run),good⟩
    · rw [if_neg ok] at ready ⊢
      obtain ⟨u,ru,abi,ret,frame,mu⟩ := shortReturn e ready.1 ready.2
      refine ⟨_,u,.next (t:=a) ra (.next (t:=w) rw0 (.next (t:=u) ru (.done u))),⟨?_,?_⟩,abi,frame⟩
      · simp only [status,sel,if_neg valid,found,if_neg ok];exact ret
      · change Untouched c.a (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s)) (view p u)
        simp only [reference,sel,if_neg valid,found,if_neg ok,mu]
        exact sw

theorem completeSelected (e : Boundary c p s) (env : Environment c p s)
    (sel : selected c.a.q = some f) (hit : index c.a.q f ≠ -1)
    (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c p s t (c.base+436)) (state : t.regs.get? .x10 = some (c.a.state)) (safe : Untouched c.a (view p s) (view p t))
    (data : Contents c.a.q c.frame (view p t) pos f) (name : AtBytes (view p t) (c.frame+208) (topic c.a.q f)) (idx : (view p t).read64 (c.frame+464) = index c.a.q f) :
    ∃ xs u, Path c p es t (selectedPath c f) xs u ∧ Good c p s u := by
  obtain ⟨v,rv,mv,v0,out⟩ := inspectSigning e h state data safe
  have sv : Untouched c.a (view p s) (view p v) := by rw [mv];exact safe
  rw [selectedPath]
  by_cases bad : invalid c.a.q f
  · rw [if_pos bad] at out ⊢
    obtain ⟨w,l,⟨a,d,ra,rd,rw0⟩,hw,sw⟩ := reject (f:=f) e (env.penalty _ sel bad) out v0 sv
      (by rw [mv];exact idx) hit
    have zero : status c.a.q = 0 := by simp only [status,sel,if_pos bad]
    obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e hw zero
      (by simp only [reference,sel,if_pos bad];exact sw)
    exact ⟨_,u,(Path.next (t:=v) rv (Path.next (t:=a) ra (Path.next (t:=d) ⟨l,rd⟩ (Path.next (t:=w) rw0 run)))),good⟩
  · rw [if_neg bad] at out ⊢
    obtain ⟨xs,u,run,good⟩ := completeValid (es:=es) (pos:=pos) e env sel bad b positive lim out v0 sv
      (by rw [mv];exact data) (by rw [mv];exact name) (by rw [mv];exact idx)
    exact ⟨_,u,.next (t:=v) rv run,good⟩

end Libp2p.RpcMsg.RISCV64
