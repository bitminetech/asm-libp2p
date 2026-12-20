import Proofs.RpcMsgRISCV64Prepare
import Models.RpcMsgRISCV64Pack
import Proofs.RpcMsgRISCV64Copy
import Proofs.RpcMsgRISCV64Stage
import Proofs.RpcMsgRISCV64Enter
import Proofs.RpcMsgRISCV64Invoke1
import Proofs.RpcMsgKey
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

theorem stay (e : Boundary c p s) (h : Beyond c m n) (k len : Nat) (fit : k+len ≤ 496) :
    Unchanged m n (c.frame+word k) len := by
  intro a ha
  apply h
  rintro (hn|hw)
  · exact e.splitStack a (ha.slice (by omega)) hn
  · exact e.stackApart _ (inFrame (ha.slice fit)) (Args.writesData hw)

theorem safeContents (e : Boundary c p s) (h : Beyond c m n) (data : Contents c.a.q c.frame m pos f) :
    Contents c.a.q c.frame n pos f := by
  apply data.congr
  intro j lo hi al
  exact (stay e h j 8 (by omega)).whole

theorem pack (e : Boundary c p s) (b : Bounded c.a.q.bytes.length f)
    (positive : 0 < f.topic.size) (lim : f.topic.size ≤ 256)
    (h : At c p s t (c.base+312)) (size : t.regs.get? .x16 = some (word f.topic.size))
    (safe : Untouched c.a (view p s) (view p t)) (data : Contents c.a.q c.frame (view p t) pos f) :
    ∃ u, Segment c.base c.caller t (packEvents c f) u ∧ Held c p s u ∧ DigestSite c u ∧
      Untouched c.a (view p s) (view p u) ∧ Contents c.a.q c.frame (view p u) pos f ∧
      AtBytes (view p u) (c.frame+208) (topic c.a.q f) ∧ (view p u).read64 (c.frame+192) = word (topic c.a.q f).length := by
  have len := topic_length b
  have small : (topic c.a.q f).length ≤ 256 := by omega
  have ne : topic c.a.q f ≠ [] := by intro eq;rw [eq,List.length_nil] at len;omega
  have src := data.name
  rw [position,if_neg (fun hz => (Nat.ne_of_gt positive) (b.topic.2 hz))] at src
  rw [← len] at size
  obtain ⟨v,rv,hv,mv,r4,r5,r6⟩ := startTopic e h size src
  have uv : Untouched c.a (view p s) (view p v) := by rw [mv];exact safe.trans ((workspace e).write _ 192 (by decide) (by decide) (by decide) _)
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
    change (view p y).read64 (c.frame+192) = word (topic c.a.q f).length
    rw [my,mw,mv]
    exact stagedSize _ _ _ small


end Libp2p.RpcMsg.RISCV64
