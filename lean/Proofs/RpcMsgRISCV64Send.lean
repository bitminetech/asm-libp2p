import Proofs.RpcMsgRISCV64Ending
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


variable {j : Nat} {seed : Word}

theorem completeSend (e : Boundary c p s) (env : AllocEnvironment c p s)
    (sel : selected c.a.q = some f) (valid : ¬ invalid c.a.q f)
    (found : free 0 c.a.q.heads = some (j,seed)) (ok : fits c.a.q f)
    (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : Held c p s t) (site : AllocSite c t) (safe : Untouched c.a (view p s) (view p t)) (ready : Pending c.a c.frame (view p t) f j seed) :
    ∃ xs u, Path c p es t (sendPath c f j) xs u ∧ Good c p s u := by
  have zero : status c.a.q = 0 := by simp only [status,sel,if_neg valid,found,if_pos ok]
  have len : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
  obtain ⟨a,ra,ha,ma⟩ := allocateCall e env h site b safe ready
  obtain ⟨d,body,post⟩ := detailsAfter e b len safe ready ma
  obtain ⟨r,rr,hr,mr,r5⟩ := readOff e ha d.result
  rw [sendPath]
  by_cases empty : heapResult (messageHeap c.a.q f) = 0
  · rw [if_pos empty]
    obtain ⟨w,rw0,hw,mw⟩ := exhaustedYes e hr r5 empty
    have same : Untouched c.a (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s)) (view p w) := by
      rw [mw,mr]
      simp only [reference,sel,if_neg valid,found,if_pos ok,if_pos empty]
      exact post
    obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e hw zero same
    exact ⟨_,u,.next (t:=a) ra (.next (t:=w) (rr.append rw0) run),good⟩
  · rw [if_neg empty]
    obtain ⟨w,rw0,hw,mw,w5⟩ := exhaustedNo e hr r5 empty
    have dw : Details c.a c.frame (view p w) f j seed := by rw [mw,mr];exact d
    obtain ⟨v,rv,hv,mv⟩ := copyPayload e b hw (w5.trans r5) dw (by rw [mw,mr];exact body) empty
    have dv : Details c.a c.frame (view p v) f j seed := by
      apply retainDetails e len dw
      rw [mv]
      exact fun x no => wroteBytes _ _ _ x (fun hx => no ((destRange e.geometry b empty).1 x hx))
    have hj : j < c.a.q.heads.length := by simpa using (vacantIndex found).2.1
    obtain ⟨k,rk,hk,dk,mk⟩ := noteSlot e hj len hv dv
    obtain ⟨y,ry,hy,my⟩ := noteAction e b positive lim ok hk dk
    have same : Untouched c.a (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s)) (view p y) := by
      rw [my,mk,mv,mw,mr]
      simp only [reference,sel,if_neg valid,found,if_pos ok,if_neg empty]
      have effect := publishSame post f j seed (outputOffset c.a.q f)
      rw [publishEq,publishEq] at effect
      exact effect
    obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e hy zero same
    exact ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=w) (rr.append rw0) (Path.next (t:=v) rv (Path.next (t:=k) rk (Path.next (t:=y) ry run))))),good⟩

end Libp2p.RpcMsg.RISCV64
