import Proofs.RpcMsgX86_64Details
import Models.RpcMsgX86_64Release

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


variable {j : Nat} {seed : Word}

theorem copyPayload (e : Boundary rights c s) (b : Bounded c.a.q.bytes.length f)
    (h : At c s t (c.base+877)) (offset : t.regs.r9 = outputOffset c.a.q f)
    (d : Details c.a c.frame (view t.mem) f j seed) (bytes : AtBytes (view t.mem) (bodySource c.a f) (payload c.a.q f)) (nz : outputOffset c.a.q f ≠ 0) :
    ∃ u, Segment rights c.base t (payloadEvents c f) u ∧ At c s u (c.base+929) ∧
      (view u.mem) = storeBytes Arm64.Memory.write8 (view t.mem) (bodyDest c.a f) (payload c.a.q f) := by
  obtain ⟨a,ra,ha,ma,a4,a5,a6⟩ := dataDest e h offset d.pending.length
  unfold payloadEvents
  by_cases empty : f.payload.size = 0
  · rw [if_pos empty,List.append_nil]
    obtain ⟨u,ru,hu,mu⟩ := zeroBytesYes e ha a6 (by rw [empty])
    have nil : payload c.a.q f = [] := List.eq_nil_of_length_eq_zero ((payloadLen b).trans empty)
    exact ⟨_,ra.append ru,hu,by rw [mu,ma,nil,storeBytes]⟩
  rw [if_neg empty]
  have small : f.payload.size < 2^64 := (messageValid e.geometry b).request
  have nonzero : word f.payload.size ≠ 0 := by
    intro eq
    exact empty ((HeapAlloc.exactWord small).symm.trans (congrArg BitVec.toNat eq))
  obtain ⟨r,rr,hr,mr,r4,r5,r6⟩ := zeroBytesNo e ha a6 nonzero
  have ptr : (view r.mem).read64 (c.frame+72) = word (c.a.q.offset+f.payload.start) := by
    rw [mr,ma,d.pending.offset,position,if_neg (fun he => empty (b.payload.2 he))]
  obtain ⟨w,rw0,hw,mw,w4,w5,w6⟩ := dataStart e hr (r4.trans a4) (r5.trans a5) (r6.trans a6) ptr
  have target : w.regs.r9 = bodyDest c.a f := by rw [w5,BitVec.add_comm];rfl
  have nonempty : payload c.a.q f ≠ [] := fun eq => empty (by rw [←payloadLen b,eq];rfl)
  obtain ⟨write,apart⟩ := destRange e.geometry b nz
  obtain ⟨u,ru,hu,mu⟩ := copyDataBytes e (payload c.a.q f) nonempty hw w4 target
    (by rw [payloadLen b];exact w6)
    ⟨by rw [mw,mr,ma];exact bytes,by rw [payloadLen b];exact small,
      fun _ hx => .inr (sourceRead e.geometry b hx),fun _ hx => outsideStack e (write _ hx),apart⟩
  exact ⟨_,(ra.append rr).append (rw0.append ru),hu,by rw [mu,mw,mr,ma]⟩

end Libp2p.RpcMsg.X86_64
