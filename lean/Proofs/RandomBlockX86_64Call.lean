import Models.RandomBlockX86_64Call
import Proofs.RandomBlockPack

namespace Libp2p.RandomBlock.X86_64

open Crypto.X86_64

theorem prepare {base : BitVec 64} {s : X86.Cpu} {before : Arm64.Memory} {drbg : BitVec 64}
    (g : Grants base s) (packed : Prepared before s drbg) :
    CallerEntry base s (Input before s drbg) 64 := by
  unfold Input
  unfold Prepared at packed
  exact {
    live := g.live
    pc := g.pc
    loaded := g.loaded
    layout := layout _
    size64 := by change 64 < 2 ^ 64; decide
    accessible := by change 64 ≤ 64; decide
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

theorem invoke {base : BitVec 64} {s : X86.Cpu} {before : Arm64.Memory} {drbg : BitVec 64}
    (g : Grants base s) (packed : Prepared before s drbg) :
    ∃ out, Returned base s out (Input before s drbg) ∧
      OutputMatches (byteView out.mem).read8 (s.regs.get .rsi)
        (seedAt before.read8 drbg) := by
  have h := prepare g packed
  have size : (Input before s drbg).bytes.size = 40 := message_length _
  obtain ⟨out, ran, result, obs⟩ := sha256_observed _ _ _ _ h
  rw [size] at ran
  exact ⟨out, ⟨ran, result, obs⟩, output_of_digest result.digest⟩

end Libp2p.RandomBlock.X86_64
