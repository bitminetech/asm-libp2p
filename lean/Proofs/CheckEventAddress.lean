import Proofs.CheckEventBuffers

namespace Libp2p.CheckEvent

variable {a : Args}

theorem childSpan (g : Geometry a) (safe : 56 ≤ a.q.extent.toNat) :
    (a.input+24).toNat + CheckAddr.addressBytes ≤ 2^64 ∧
    (a.input+24).toNat % CheckAddr.alignment = 0 := by
  have span := g.spans a.input a.q.extent.toNat (by simp [Args.buffers])
  have aligned := g.aligned a.input a.q.extent.toNat (by simp [Args.buffers])
  simp [CheckAddr.addressBytes, CheckAddr.alignment,BitVec.toNat_add]
  omega

theorem childByte (safe : 56 ≤ a.q.extent.toNat) (i : Nat) (hi : i < CheckAddr.addressBytes) :
    covers a.input a.q.extent.toNat (a.input+24+word i) :=
  covers.slice (i:=24) (n:=32) ⟨i,hi,rfl⟩ safe

theorem childRead (safe : 56 ≤ a.q.extent.toNat) :
    a.readable (a.input+24) ∧ a.readable (a.input+32) :=
  ⟨.inr (.inl ⟨24,by omega,by decide,rfl⟩),.inr (.inl ⟨32,by omega,by decide,rfl⟩)⟩

end Libp2p.CheckEvent
