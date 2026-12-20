import Proofs.RpcMsgX86_64Space
import Proofs.RpcMsgX86_64Branch6
import Proofs.RpcMsgX86_64Pack
import Proofs.RpcMsgX86_64Start
import Proofs.RpcMsgX86_64Allocate
import Proofs.RpcMsgX86_64Invoke2
import Models.RpcMsgX86_64Room
import Proofs.RpcMsgRoomData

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


theorem pendingSafe (e : Boundary rights c s) {j : Nat} {seed : Word} (fit : (topic c.a.q f).length ≤ 256)
    (h : Pending c.a c.frame m f j seed) (beyond : Beyond c m n) :
    Pending c.a c.frame n f j seed := by
  apply h.congr
  · intro k lo hi al
    exact shield e beyond k ⟨k,by omega,by omega,al,rfl⟩ (by omega)
  · exact stay e beyond 208 _ (by omega)

theorem reserve (e : Boundary rights c s) (j : Nat) (seed : Word) (h : At c s t (c.base+730))
    (slotIx : t.regs.r8 = word j) (row : t.regs.r9 = c.a.state+slot c.a.q j)
    (headAt : t.regs.r11 = seed) (safe : Untouched c.a (view s.mem) (view t.mem))
    (b : Bounded c.a.q.bytes.length f) (lim : f.topic.size ≤ 256)
    (data : Contents c.a.q c.frame (view t.mem) pos f) (name : AtBytes (view t.mem) (c.frame+208) (topic c.a.q f)) (idx : (view t.mem).read64 (c.frame+464) = index c.a.q f) :
    ∃ u, Segment rights c.base t (roomEvents c f) u ∧ Untouched c.a (view s.mem) (view u.mem) ∧
      (if fits c.a.q f then Held c s u ∧ AllocSite c u ∧ Pending c.a c.frame (view u.mem) f j seed
       else At c s u (c.base+1218) ∧ u.regs.rax = 1#64) := by
  obtain ⟨a,ra,ha,ma⟩ := saveSlot e h slotIx row headAt
  have sa : Untouched c.a (view s.mem) (view a.mem) := by
    rw [ma]
    exact ((safe.trans ((workspace e).write _ 96 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 104 (by decide) (by decide) (by decide) _))
  have cap := headerSize e.geometry
  have act : (c.a.actions,c.a.q.capacity) ∈ c.a.buffers := by simp [Args.buffers]
  have c0 := Args.firstWord act (by omega)
  have c8 := Args.access (i:=8) act (by omega)
  have c16 := Args.access (i:=16) act (by omega)
  have input := initialData e
  obtain ⟨r,rr,hr,mr,r1,r4,r5,r6⟩ := readSpace e ha c0 ((sa.wordAt c0).trans input.capacity)
    c8 ((sa.wordAt c8).trans input.first) c16 ((sa.wordAt c16).trans input.count)
  obtain ⟨d,rd,hd,md,d1,d4,d5,d6,d7,d0⟩ := required e (word f.topic.size) hr r1 r4 r5 r6
    (by rw [mr,ma,readAt _ c.frame 104 128 _ (by decide) (by decide) (by decide),readAt _ c.frame 96 128 _ (by decide) (by decide) (by decide)];exact data.nameLen)
  rw [needed lim] at d7
  have sd : Untouched c.a (view s.mem) (view d.mem) := by rw [md,mr];exact sa
  unfold roomEvents
  by_cases ok : fits c.a.q f
  · rw [if_pos ok]
    obtain ⟨k,rk,hk,mk,k1,k5,k6,k7⟩ := enoughYes e hd d4 d7 ((roomTest e.geometry lim).mpr ok)
    obtain ⟨w,rw0,hw,mw,w0,w1,w2⟩ := allocArgs e hk (k1.trans d1) (k5.trans d5) (k6.trans d6) (k7.trans d7)
    obtain ⟨u,ru,hu,call,su,beyond⟩ := toAlloc e hw w0 w1 w2
    refine ⟨_,(((ra.append rr).append rd).append rk).append (rw0.append ru),?_,?_⟩
    · apply Untouched.trans _ su
      rw [mw,mk]
      exact (((sd.trans ((workspace e).write _ 480 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 488 (by decide) (by decide) (by decide) _)).trans ((workspace e).write _ 496 (by decide) (by decide) (by decide) _))
    · rw [if_pos ok]
      have len : (topic c.a.q f).length ≤ 256 := by rw [topic_length b];exact lim
      refine ⟨hu,call,pendingSafe e len ?_ beyond⟩
      have dest : word c.a.q.first + word c.a.q.count + c.a.actions = c.a.dest := by
        rw [BitVec.add_comm _ c.a.actions];simp only [Args.dest,word,BitVec.ofNat_add]
      rw [mw,mk,md,mr,ma,dest,show word c.a.q.count + word (size f) = word (c.a.q.count+size f) from (BitVec.ofNat_add ..).symm]
      exact madePending j seed data idx name len
  · rw [if_neg ok]
    have less := mt (roomTest e.geometry lim).mp ok
    obtain ⟨k,rk,hk,mk,k0⟩ := enoughNo e hd d4 d7 (Nat.lt_of_not_ge less)
    obtain ⟨u,ru,hu,mu,u0⟩ := overflowYes e hk
    refine ⟨_,(((ra.append rr).append rd).append rk).append ru,by rw [mu,mk];exact sd,?_⟩
    rw [if_neg ok]
    exact ⟨hu,u0.trans (k0.trans d0)⟩

end Libp2p.RpcMsg.X86_64
