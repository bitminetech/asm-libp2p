import Proofs.RpcSubRISCV64Quit
import Proofs.RpcSubRISCV64Choice
import Proofs.RpcSubRISCV64Lookup
import Proofs.RpcSubRISCV64Start
import Proofs.RpcSubRISCV64Decode
import Proofs.RpcSubRISCV64Restore
import Requirements.RpcSubRISCV64Execution
import Proofs.RpcSubPreserve
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem completeReturn (e : Boundary c p s) (h : At c p s t (c.base+924))
    (zero : status c.a.q = 0) (effect : Untouched c.a (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s)) (view p t)) :
    ∃ xs u, Path c p es t (ignorePath c) xs u ∧ Good c p s u := by
  obtain ⟨u,ru,abi,ret,frame,mu⟩ := finish e h
  refine ⟨_,u,.next (t:=u) ru (.done u),⟨?_,?_⟩,abi,frame⟩
  · rw [zero]; exact ret
  · change Untouched c.a (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s)) (view p u)
    rw [mu];exact effect

theorem completeIgnore (e : Boundary c p s) (sel : selected c.a.q = none)
    (h : At c p s t (c.base+924)) (safe : Untouched c.a (view p s) (view p t)) :
    ∃ xs u, Path c p es t (ignorePath c) xs u ∧ Good c p s u := by
  apply completeReturn e h
  · rw [status,sel]
  · rw [reference,sel];exact safe

theorem completeDeparture (e : Boundary c p s) (env : Environment c p s) (ix : Nat)
    (hi : ix < c.a.q.entries.length) (sel : selected c.a.q = some (f,ix))
    (diff : member c.a.q ix &&& 1 ≠ f.subscribe) (fits : PeerTopic.fits (notification c.a.q f))
    (no : f.subscribe = 0) (lim : (topic c.a.q f).length ≤ 256)
    (h : At c p s t (c.base+760)) (data : Payload c.a c.frame (view p t) f ix)
    (ready : Ready c.a (view p s) (view p t)) (safe : Untouched c.a (appended c.a f (view p s)) (view p t)) :
    ∃ xs u, Path c p es t (departPath c ix) xs u ∧ Good c p s u := by
  have zero : status c.a.q = 0 := by
    simp only [status,sel,if_neg diff,PeerTopic.statusEq,if_pos fits]
  have left : Untouched c.a (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s))
      (leave .riscv64 Arm64.Memory.write64 (c.a.sub ix) (c.a.topic ix) c.a.q ix (view p t)) := by
    simp only [reference,sel,change,if_neg diff,if_pos fits,if_pos no]
    exact safe.leaving _ _
  obtain ⟨v,rv,mv,out⟩ := checkMesh e ix hi h data ready
  have dv : Payload c.a c.frame (view p v) f ix := by rw [mv];exact data
  rw [departPath]
  by_cases off : offMesh c.a.q ix
  · rw [if_pos off] at out ⊢
    obtain ⟨w,rw0,hw,sw⟩ := retire e ix hi out dv ready (by rw [mv,leftMesh,if_pos off];exact fun _ _ => rfl)
    obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e hw zero (left.trans sw)
    exact ⟨_,u,.next (t:=v) rv (.next (t:=w) rw0 run),good⟩
  · rw [if_neg off] at out ⊢
    obtain ⟨a,b,l,ra,rb,hb,db,sb⟩ := detachMesh e (env.remove _ _ sel diff fits no off) ix hi off
      out.1 out.2 dv lim (by rw [mv];exact ready)
    rw [mv] at sb
    obtain ⟨w,rw0,hw,sw⟩ := retire e ix hi hb db ready sb
    obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e hw zero (left.trans sw)
    exact ⟨_,u,(Path.next (t:=v) rv (Path.next (t:=a) ra (Path.next (t:=b) ⟨l,rb⟩ (Path.next (t:=w) rw0 run)))),good⟩

end Libp2p.RpcSub.RISCV64
