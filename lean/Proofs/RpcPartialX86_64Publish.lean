import Proofs.RpcPartialX86_64Write
import Proofs.RpcPartialX86_64Restore

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem fillName (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c s t (c.base+830)) (data : Payload c.a.q c.frame (view t.mem) f) (dest : (view t.mem).read64 (c.frame+488) = c.a.dest) (prev : Untouched c.a (ShellEvent.appendRecord Arm64.Memory.write64 c.a.actions (action c.a.q f) (view s.mem)) (view t.mem)) :
    ∃ u, Segment rights c.base t (storeEvents c f ++ copyNameEvents c f) u ∧ At c s u (c.base+985) ∧
      Untouched c.a (record Arm64.Memory.write64 Arm64.Memory.write8 c.a.actions c.a.q f (view s.mem)) (view u.mem) := by
  obtain ⟨v,rv,hv,dv,mv,v4⟩ := writeFields e b lim ok h data dest
  obtain ⟨w,rw0,hw,mw,w4,w5,w6⟩ := startName e hv v4 dv.size
  have len := topic_length b
  have ne : topic c.a.q f ≠ [] := by intro e;rw [e,List.length_nil] at len;omega
  rw [← len] at w6
  have src (x : Word) (hx : covers (c.frame+208) (topic c.a.q f).length x) :
      c.stackBytes x := inFrame (covers.slice (i:=208) hx (by omega))
  have dst (x : Word) (hx : covers (c.a.dest+88) (topic c.a.q f).length x) :=
    tailAt e.geometry ok b hx
  have name : AtBytes (view w.mem) (c.frame+208) (topic c.a.q f) := by rw [mw];exact dv.name
  obtain ⟨u,ru,hu,mu⟩ := publishBytes e (topic c.a.q f) ne hw w4 w5 w6
    ⟨name,by omega,fun _ hx => .inl (src _ hx),
     fun _ hx => ⟨.inr (dst _ hx),fun hy =>
       e.stackApart _ (inFrame (hy.within (by decide))) (Args.writesData (dst _ hx))⟩,
     fun _ hx hy => e.stackApart _ (src _ hx) (Args.writesData (dst _ hy))⟩
  refine ⟨u,rv.append (rw0.append ru),hu,?_⟩
  rw [mu,mw,mv]
  exact prev.recorded

theorem emit (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256) (ok : ShellEvent.Fits (action c.a.q f))
    (h : At c s t (c.base+830)) (data : Payload c.a.q c.frame (view t.mem) f) (dest : (view t.mem).read64 (c.frame+488) = c.a.dest) (prev : Untouched c.a (ShellEvent.appendRecord Arm64.Memory.write64 c.a.actions (action c.a.q f) (view s.mem)) (view t.mem)) :
    ∃ u, Segment rights c.base t (emitEvents c f) u ∧ At c s u (c.base+1009) ∧
      Untouched c.a ((record Arm64.Memory.write64 Arm64.Memory.write8 c.a.actions c.a.q f (view s.mem)).write64 c.a.retained 1) (view u.mem) := by
  obtain ⟨v,rv,hv,done⟩ := fillName e b positive lim ok h data dest prev
  obtain ⟨w,rw0,hw,mw,w6⟩ := one e hv
  obtain ⟨y,ry,hy,my,y6⟩ := acceptedYes e hw
  obtain ⟨u,ru,hu,mu⟩ := saveOutcome e hy (y6.trans w6) (fun _ hx => .inl hx)
  refine ⟨u,((rv.append rw0).append ry).append ru,hu,?_⟩
  rw [mu,my,mw]
  exact done.store _ _

theorem ignorePacket (e : Boundary rights c s) (h : At c s t (c.base+994)) (safe : Untouched c.a (view s.mem) (view t.mem)) :
    ∃ u, Segment rights c.base t (ignoreEvents c) u ∧ At c s u (c.base+1009) ∧ Untouched c.a ((view s.mem).write64 c.a.retained 0) (view u.mem) := by
  obtain ⟨v,rv,hv,mv,v6⟩ := zeroResult e h
  obtain ⟨u,ru,hu,mu⟩ := saveOutcome e hv v6 (fun _ hx => .inl hx)
  refine ⟨u,rv.append ru,hu,?_⟩
  rw [mu,mv]
  exact safe.store _ _

end Libp2p.RpcPartial.X86_64
