import Proofs.RpcMsgX86_64Prepare
import Models.RpcMsgX86_64Pack
import Proofs.RpcMsgX86_64Copy
import Proofs.RpcMsgX86_64Stage
import Proofs.RpcMsgX86_64Enter
import Proofs.RpcMsgX86_64Invoke1
import Proofs.RpcMsgKey

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem inFrame (r : covers c.frame 496 x) : c.stackBytes x := by
  have eq : c.frame = c.frame-4096 + word 4096 := by bv_omega
  rw [eq] at r
  exact r.slice (by decide)

theorem afterSlots (k n : Nat) (lo : 48 ≤ k) (hi : k+n ≤ 496)
    (r : covers (c.frame+word k) n x) : ¬protectedByte c x := by
  have sep := separateOffsets (i:=k) (j:=0) (m:=n) (n:=48) c.frame (by omega) (by decide)
    (.inr (by omega))
  rintro (hx|hx)
  · exact sep x r (by simpa [word] using hx)
  · exact separateOffsets (i:=k) (j:=624) (m:=n) (n:=16) c.frame (by omega) (by decide)
      (.inl (by omega)) x r hx

theorem stay (e : Boundary rights c s) (h : Beyond c m n) (k len : Nat) (fit : k+len ≤ 496) :
    Unchanged m n (c.frame+word k) len := by
  intro a ha
  apply h
  rintro (hn|hw)
  · exact e.splitStack a (ha.slice (by omega)) hn
  · exact e.stackApart _ (inFrame (ha.slice fit)) (Args.writesData hw)

theorem safeContents (e : Boundary rights c s) (h : Beyond c m n) (data : Contents c.a.q c.frame m pos f) :
    Contents c.a.q c.frame n pos f := by
  apply data.congr
  intro j lo hi al
  exact (stay e h j 8 (by omega)).whole

theorem pack (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c s t (c.base+411)) (size : t.regs.r10 = word f.topic.size)
    (safe : Untouched c.a (view s.mem) (view t.mem)) (data : Contents c.a.q c.frame (view t.mem) pos f) :
    ∃ u, Segment rights c.base t (packEvents c f) u ∧ Held c s u ∧ DigestSite c u ∧
      Untouched c.a (view s.mem) (view u.mem) ∧ Contents c.a.q c.frame (view u.mem) pos f ∧
      AtBytes (view u.mem) (c.frame+208) (topic c.a.q f) ∧ (view u.mem).read64 (c.frame+192) = word (topic c.a.q f).length := by
  have len := topic_length b
  have small : (topic c.a.q f).length ≤ 256 := by omega
  have ne : topic c.a.q f ≠ [] := by intro eq;rw [eq,List.length_nil] at len;omega
  have src := data.name
  rw [position,if_neg (fun hz => (Nat.ne_of_gt positive) (b.topic.2 hz))] at src
  rw [← len] at size
  obtain ⟨v,rv,hv,mv,r4,r5,r6⟩ := startTopic e h size src
  have uv : Untouched c.a (view s.mem) (view v.mem) := by rw [mv];exact safe.trans ((workspace e).write _ 192 (by decide) (by decide) (by decide) _)
  have dest (a : Word) (ha : covers (c.frame+208) (topic c.a.q f).length a) :
      c.stackBytes a ∧ ¬protectedByte c a :=
    ⟨inFrame (covers.slice (i:=208) ha (by omega)),afterSlots 208 _ (by decide) (by omega) ha⟩
  obtain ⟨w,rw0,hw,mw⟩ := stageBytes e (topic c.a.q f) ne hv r4 r5 r6
    ⟨inputName e.geometry (initialData e) uv b,by omega,
     fun _ hx => .inr (e.geometry.inPacket b _ hx),
     fun _ hx => ⟨.inl (dest _ hx).1,(dest _ hx).2⟩,
     fun _ hx hy => e.stackApart _ (dest _ hy).1 (e.geometry.inPacket b _ hx)⟩
  obtain ⟨y,ry,hy,my,i0,i1,i2⟩ := hashArgs e hw
  obtain ⟨u,ru,hu,site,unt,beyond⟩ := toDigest e hy i0 i1 i2
  refine ⟨u,((rv.append rw0).append ry).append ru,hu,site,?_,?_,?_,?_⟩
  · apply Untouched.trans _ unt
    rw [my,mw]
    apply uv.trans
    intro x hx
    exact wroteBytes _ _ _ _ (fun hy => e.stackApart _ (dest _ hy).1 hx)
  · apply safeContents e beyond
    rw [my,mw,mv]
    exact (data.work 192 (by decide) (by decide) _).staged small
  · refine AtBytes.congr ?_ (stay e beyond 208 _ (by omega))
    rw [my,mw]
    exact wroteName _ _ _ (by omega)
  · refine (shield e beyond 192 ⟨192,by decide,by decide,by decide,rfl⟩ (by decide)).trans ?_
    change (view y.mem).read64 (c.frame+192) = word (topic c.a.q f).length
    rw [my,mw,mv]
    exact stagedSize _ _ _ small


end Libp2p.RpcMsg.X86_64
