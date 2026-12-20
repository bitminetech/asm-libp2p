import Proofs.RpcMsgRISCV64Details
import Models.RpcMsgRISCV64Release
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


variable {j : Nat} {seed : Word}

theorem copyPayload (e : Boundary c p s) (b : Bounded c.a.q.bytes.length f)
    (h : At c p s t (c.base+712)) (offset : t.regs.get? .x15 = some (outputOffset c.a.q f))
    (d : Details c.a c.frame (view p t) f j seed) (bytes : AtBytes (view p t) (bodySource c.a f) (payload c.a.q f)) (nz : outputOffset c.a.q f ≠ 0) :
    ∃ u, Segment c.base c.caller t (payloadEvents c f) u ∧ At c p s u (c.base+760) ∧
      (view p u) = storeBytes Arm64.Memory.write8 (view p t) (bodyDest c.a f) (payload c.a.q f) := by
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
  have ptr : (view p r).read64 (c.frame+72) = word (c.a.q.offset+f.payload.start) := by
    rw [mr,ma,d.pending.offset,position,if_neg (fun he => empty (b.payload.2 he))]
  obtain ⟨w,rw0,hw,mw,w4,w5,w6⟩ := dataStart e hr (r4.trans a4) (r5.trans a5) (r6.trans a6) ptr
  have target : w.regs.get? .x15 = some (bodyDest c.a f) := by rw [w5,BitVec.add_comm];rfl
  have nonempty : payload c.a.q f ≠ [] := fun eq => empty (by rw [←payloadLen b,eq];rfl)
  obtain ⟨write,apart⟩ := destRange e.geometry b nz
  obtain ⟨u,ru,hu,mu⟩ := copyDataBytes e (payload c.a.q f) nonempty hw w4 target
    (by rw [payloadLen b];exact w6)
    ⟨by rw [mw,mr,ma];exact bytes,by rw [payloadLen b];exact small,
      fun _ hx => .inr (sourceRead e.geometry b hx),fun _ hx => outsideStack e (write _ hx),apart⟩
  exact ⟨_,(ra.append rr).append (rw0.append ru),hu,by rw [mu,mw,mr,ma]⟩

end Libp2p.RpcMsg.RISCV64
