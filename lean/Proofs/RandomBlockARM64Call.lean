import Models.RandomBlockARM64Call
import Proofs.RandomBlockPack

namespace Libp2p.RandomBlock.ARM64

open Crypto.ARM64.Imported

theorem prepare {base : BitVec 64} {s : Arm64.State} {before : Arm64.Memory} {drbg : BitVec 64}
    (g : Grants base s) (packed : Prepared before s drbg) :
    CallerEntry base s (Input before s drbg) 64 := by
  unfold Input
  unfold Prepared at packed
  exact {
    layout := layout _
    size64 := by change 64 < 2 ^ 64; decide
    accessible := by change 64 ≤ 64; decide
    headerFits := by decide
    length := by unfold material; rw [message_length]; decide
    messageAligned := g.messageAligned
    digestAligned := g.digestAligned
    stackAligned := g.stackAligned
    stackAvailable := g.stackAvailable
    inputValid := g.inputValid
    outputValid := g.outputValid
    stackValid := g.stackValid
    imageValid := g.imageValid
    outputInput := g.outputInput
    outputStack := g.outputStack
    outputImage := g.outputImage
    stackInput := g.stackInput
    stackImage := g.stackImage
    inputRead := g.inputRead
    stackRead := g.stackRead
    stackWrite := g.stackWrite
    outputWrite := g.outputWrite
    sizeValue := packed.total
    offsetValue := packed.start
    countValue := by unfold material; rw [message_length]; exact packed.count
    bytes := packed.bytes
    pc := g.pc
    running := g.running
    loaded := g.loaded
  }

theorem invoke {base : BitVec 64} {s : Arm64.State} {before : Arm64.Memory} {drbg : BitVec 64}
    (g : Grants base s) (packed : Prepared before s drbg) :
    ∃ out, Returned base s out ∧
      OutputMatches out.mem.read8 (s.readReg64 .x1)
        (seedAt before.read8 drbg) := by
  have h := prepare g packed
  have size : (Input before s drbg).bytes.size = 40 := message_length _
  obtain ⟨out, ran, steps, stable, saved, sp, pc, status, live, digest, frame, access, obs⟩ :=
    sha256_callable _ _ _ _ h
  rw [size] at ran access obs
  exact ⟨out, ⟨ran, steps, stable, saved, sp, pc, status, live, frame, access, obs⟩,
    output_of_digest digest⟩

end Libp2p.RandomBlock.ARM64
