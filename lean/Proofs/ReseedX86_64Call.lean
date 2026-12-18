import Models.ReseedX86_64Call
import Proofs.ReseedPack

namespace Libp2p.Reseed.X86_64

open Crypto.X86_64

theorem prepare {base : BitVec 64} {s : X86.Cpu} {before : Arm64.Memory} {entropy : BitVec 64}
    (g : Grants base s) (packed : Prepared before s entropy) :
    CallerEntry base s (Input before s entropy) 88 := by
  unfold Input
  unfold Prepared at packed
  exact {
    live := g.live
    pc := g.pc
    loaded := g.loaded
    layout := layout _ _
    size64 := by change 88 < 2 ^ 64; decide
    accessible := by change 88 ≤ 88; decide
    bound := by unfold material; rw [message_length]; decide
    stackAligned := g.stackAligned
    inputAligned := g.inputAligned
    inputValid := g.inputValid
    outputValid := g.outputValid
    stackValid := g.stackValid
    imageValid := g.imageValid
    inputStack := g.inputStack
    imageStack := g.imageStack
    stackOutput := g.stackOutput
    imageOutput := g.imageOutput
    inputOutput := g.inputOutput
    imageCanonical := g.imageCanonical
    returnCanonical := g.returnCanonical
    sizeWord := by rw [byteView_read64]; exact packed.total
    offsetWord := by unfold headerOffset; rw [byteView_read64]; exact packed.start
    countWord := by unfold headerLength material; rw [message_length, byteView_read64, packed.count]; rfl
    bytes := packed.bytes
  }

theorem invoke {base : BitVec 64} {s : X86.Cpu} {before : Arm64.Memory} {entropy : BitVec 64}
    (g : Grants base s) (packed : Prepared before s entropy) :
    ∃ out, Returned base s out (Input before s entropy) ∧
      OutputMatches (byteView out.mem).read8 (s.regs.get .rsi)
        (blockAt before.read8 (s.regs.get .rsi)) (blockAt before.read8 entropy) := by
  have h := prepare g packed
  have size : (Input before s entropy).bytes.size = 64 := message_length _ _
  obtain ⟨out, ran, result, obs⟩ := sha256_observed _ _ _ _ h
  rw [size] at ran
  exact ⟨out, ⟨ran, result, obs⟩, output_of_digest result.digest⟩

end Libp2p.Reseed.X86_64
