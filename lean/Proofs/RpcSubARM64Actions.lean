import Proofs.RpcSubARM64Ending
import Proofs.RpcSubARM64Compare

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


theorem completeNotify (e : Boundary c s) (env : Environment c s) (ix : Nat) (hi : ix < c.a.q.entries.length)
    (sel : selected c.a.q = some (f,ix)) (diff : member c.a.q ix &&& 1 ≠ f.subscribe)
    (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+612)) (flag : t.readReg64 .x7 = f.subscribe)
    (safe : Untouched c.a s.mem t.mem) (data : Payload c.a c.frame t.mem f ix) :
    ∃ xs u, Path c es t (notifyPath c f ix) xs u ∧ Good c s u := by
  obtain ⟨a,y,v,ra,ry,rv,out⟩ := announce e (env.notify _ _ sel diff) ix b lim h flag safe data
  rw [notifyPath]
  by_cases fits : PeerTopic.fits (notification c.a.q f)
  · rw [if_pos fits] at out ⊢
    obtain ⟨hv,dv,ready,sv⟩ := out
    obtain ⟨w,rw0,mw,out⟩ := classify e hv dv
    have dw : Payload c.a c.frame w.mem f ix := by rw [mw];exact dv
    have wr : Ready c.a s.mem w.mem := by rw [mw];exact ready
    by_cases no : f.subscribe = 0
    · rw [if_pos no] at out ⊢
      obtain ⟨xs,u,run,good⟩ := completeDeparture (es:=es) e env ix hi sel diff fits no
        (by rw [topic_length b];exact lim) out dw wr (by rw [mw];exact sv)
      exact ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=y) ry (Path.next (t:=v) rv (Path.next (t:=w) rw0 run)))),good⟩
    · rw [if_neg no] at out ⊢
      obtain ⟨d,rd,hd,md⟩ := subscribe e ix hi b positive lim out dw wr
      have zero : status c.a.q = 0 := by
        simp only [status,sel,if_neg diff,PeerTopic.statusEq,if_pos fits]
      have sd : Untouched c.a (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem) d.mem := by
        rw [md,mw]
        simp only [reference,sel,change,if_neg diff,if_pos fits,if_neg no]
        exact sv.joining ix f
      obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e hd zero sd
      exact ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=y) ry (Path.next (t:=v) rv (Path.next (t:=w) rw0 (.next (t:=d) rd run))))),good⟩
  · rw [if_neg fits] at out ⊢
    obtain ⟨u,ru,abi,ret,frame,mu⟩ := shortReturn e out.1 out.2.1
    refine ⟨_,u,(Path.next (t:=a) ra (Path.next (t:=y) ry (Path.next (t:=v) rv (.next (t:=u) ru (.done u))))),⟨?_,?_⟩,abi,frame⟩
    · simp only [status,sel,if_neg diff,PeerTopic.statusEq,if_neg fits];exact ret
    · change Untouched c.a (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem) u.mem
      simp only [mu,reference,sel,change,if_neg diff,if_neg fits]
      exact out.2.2

theorem completeCompare (e : Boundary c s) (env : Environment c s) (ix : Nat)
    (sel : selected c.a.q = some (f,ix)) (ch : choose c.a.q f = some ix)
    (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+512)) (ix4 : t.readReg64 .x4 = word ix)
    (safe : Untouched c.a s.mem t.mem) (data : Contents c.a.q c.frame t.mem pos f) (name : AtBytes t.mem (c.frame+208) (topic c.a.q f))
    (size : t.mem.read64 (c.frame+192) = word (topic c.a.q f).length) (tag : t.mem.read64 (c.frame+200) = Hash.digest (topic c.a.q f))
    (idx : t.mem.read64 (c.frame+464) = index c.a.q f) :
    ∃ xs u, Path c es t (comparePath c f ix) xs u ∧ Good c s u := by
  have hi := (chosen e.geometry ch).1
  obtain ⟨v,rv,sv,dv,out⟩ := compareFlags e ix hi (by rw [topic_length b];exact lim)
    h ix4 safe data name size tag idx
  rw [comparePath]
  by_cases same : member c.a.q ix &&& 1 = f.subscribe
  · rw [if_pos same] at out ⊢
    have zero : status c.a.q = 0 := by simp only [status,sel,if_pos same]
    by_cases no : f.subscribe = 0
    · rw [if_pos no] at out ⊢
      obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e out zero
        (by simp only [reference,sel,change,if_pos same,if_pos no];exact sv)
      exact ⟨_,u,.next (t:=v) rv run,good⟩
    · rw [if_neg no] at out ⊢
      have row := e.geometry.layout hi
      have old := row.memberAt (Ready.node e.geometry sv.ready) (initialData e) hi
      obtain ⟨w,rw0,hw,mw⟩ := setSubscription e ix row out dv old
      have sw : Untouched c.a (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem) w.mem := by
        simp only [mw,reference,sel,change,if_pos same,if_neg no]
        exact sv.store _ _
      obtain ⟨xs,u,run,good⟩ := completeReturn (es:=es) e hw zero sw
      exact ⟨_,u,.next (t:=v) rv (.next (t:=w) rw0 run),good⟩
  · rw [if_neg same] at out ⊢
    obtain ⟨xs,u,run,good⟩ := completeNotify (es:=es) e env ix hi sel same b positive lim out.1 out.2 sv dv
    exact ⟨_,u,.next (t:=v) rv run,good⟩

end Libp2p.RpcSub.ARM64
