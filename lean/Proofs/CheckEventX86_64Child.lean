import Proofs.CheckEventX86_64Jump

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false

variable {c : Call} {r : Rights} {s t u : Cpu}

variable {x : Cpu}


theorem childEntry (e : Boundary r c s) (h : Sent c s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) : CheckAddr.X86_64.Entry c.addr t := by
  obtain ⟨span,aligned⟩ := childSpan e.geometry safe

  refine ⟨?_,h.active,h.pc,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold CheckAddr.X86_64.ImageLoaded
    rw [← e.child]
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec (h.same _ (fun hw => e.childApart _ hw ⟨j,List.mem_range.mp hj,rfl⟩))
  · rw [h.ptr];exact span
  · intro j hj
    unfold CheckAddr.X86_64.field
    rw [h.ptr]
    exact e.canonicalData _ (.inl (childByte safe j hj))
  · rw [h.ptr];exact aligned
  · intro j
    rw [h.sp]
    exact e.canonicalStack _ ⟨j.val,by omega,rfl⟩
  · rw [h.sp,BitVec.sub_eq_add_neg,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),
      Nat.add_mod,e.aligned];rfl
  · rw [h.link];exact e.target 1372 (by decide)
  · intro j hj
    rw [h.link,Call.resume,Call.addr,BitVec.add_assoc]
    have bound : j < 30 := (show ∀ o ∈ CheckAddr.X86_64.offsets, o < 30 by decide +kernel) _ hj
    intro eq
    have q := congrArg BitVec.toNat ((BitVec.add_right_inj c.base).mp eq)
    simp [BitVec.toNat_add] at q
    omega

theorem childStatus (e : Boundary r c s) (h : Sent c s x t)
    (safe : 56 ≤ c.a.q.extent.toNat) (seen : Seen c.a.q .address) :
    CheckAddr.X86_64.referenceStatus t = CheckAddr.status (c.a.q.event 24) (c.a.q.event 32) := by

  have readSame (p : Word) (hp : c.a.readable p) : read t.mem p = read s.mem p := by
    have k : Unchanged (view s.mem) (view t.mem) p 8 :=
      fun y hy => h.same y fun w => e.stackApart y w (Args.readData hp y hy)
    exact (readView t.mem _).trans (k.whole.trans (readView s.mem _).symm)
  have inputs := e.inputs.transfer readSame (d:=t.mem.read) (fun y hy => h.same y fun w => e.stackApart y w hy)
  simp only [CheckAddr.X86_64.referenceStatus, CheckAddr.X86_64.familyWord,CheckAddr.X86_64.portWord,CheckAddr.X86_64.field,h.ptr,
    CheckAddr.familyOffset,CheckAddr.portOffset,BitVec.add_assoc]
  congr 1
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact inputs.family seen safe
  · exact inputs.port seen safe

end Libp2p.CheckEvent.X86_64
