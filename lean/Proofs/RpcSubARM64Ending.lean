import Proofs.RpcSubARM64Quit
import Proofs.RpcSubARM64Choice
import Proofs.RpcSubARM64Lookup
import Proofs.RpcSubARM64Start
import Proofs.RpcSubARM64Decode
import Proofs.RpcSubARM64Restore
import Requirements.RpcSubARM64Execution
import Proofs.RpcSubPreserve

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem completeReturn (e : Boundary c s) (h : At c s t (c.base+952))
    (zero : status c.a.q = 0) (effect : Untouched c.a (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem) t.mem) :
    ∃ xs u, Path c es t (ignorePath c) xs u ∧ Good c s u := by
  obtain ⟨u,ru,abi,ret,frame,mu⟩ := finish e h
  refine ⟨_,u,.next (t:=u) ru (.done u),⟨?_,?_⟩,abi,frame⟩
  · rw [zero]; exact ret
  · change Untouched c.a (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem) u.mem
    rw [mu];exact effect

theorem completeIgnore (e : Boundary c s) (sel : selected c.a.q = none)
    (h : At c s t (c.base+952)) (safe : Untouched c.a s.mem t.mem) :
    ∃ xs u, Path c es t (ignorePath c) xs u ∧ Good c s u := by
  apply completeReturn e h
  · rw [status,sel]
  · rw [reference,sel];exact safe

theorem completeDeparture (e : Boundary c s) (env : Environment c s) (ix : Nat)
    (hi : ix < c.a.q.entries.length) (sel : selected c.a.q = some (f,ix))
    (diff : member c.a.q ix &&& 1 ≠ f.subscribe) (fits : PeerTopic.fits (notification c.a.q f))
    (no : f.subscribe = 0) (lim : (topic c.a.q f).length ≤ 256)
    (h : At c s t (c.base+824)) (data : Payload c.a c.frame t.mem f ix)
    (ready : Ready c.a s.mem t.mem) (safe : Untouched c.a (appended c.a f s.mem) t.mem) :
    ∃ xs u, Path c es t (departPath c ix) xs u ∧ Good c s u := by
  have zero : status c.a.q = 0 := by
    simp only [status,sel,if_neg diff,PeerTopic.statusEq,if_pos fits]
  have left : Untouched c.a (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem)
      (leave .arm64 Arm64.Memory.write64 (c.a.sub ix) (c.a.topic ix) c.a.q ix t.mem) := by
    simp only [reference,sel,change,if_neg diff,if_pos fits,if_pos no]
    exact safe.leaving _ _
  obtain ⟨v,rv,mv,out⟩ := checkMesh e ix hi h data ready
  have dv : Payload c.a c.frame v.mem f ix := by rw [mv];exact data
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

end Libp2p.RpcSub.ARM64
