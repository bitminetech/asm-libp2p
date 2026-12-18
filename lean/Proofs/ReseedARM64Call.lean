import Models.ReseedARM64Call
import Proofs.ReseedPack

namespace Libp2p.Reseed.ARM64

open Crypto.ARM64.Imported

theorem prepare {base : BitVec 64} {s : Arm64.State} {before : Arm64.Memory} {entropy : BitVec 64}
    (g : Grants base s) (packed : Prepared before s entropy) :
    CallerEntry base s (Input before s entropy) 88 := by
  unfold Input
  unfold Prepared at packed
  exact {
    layout := layout _ _
    size64 := by change 88 < 2 ^ 64; decide
    accessible := by change 88 ≤ 88; decide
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

theorem invoke {base : BitVec 64} {s : Arm64.State} {before : Arm64.Memory} {entropy : BitVec 64}
    (g : Grants base s) (packed : Prepared before s entropy) :
    ∃ out, Returned base s out ∧
      OutputMatches out.mem.read8 (s.readReg64 .x1)
        (blockAt before.read8 (s.readReg64 .x1)) (blockAt before.read8 entropy) := by
  have h := prepare g packed
  have size : (Input before s entropy).bytes.size = 64 := message_length _ _
  obtain ⟨out, ran, steps, stable, saved, sp, pc, status, live, digest, frame, access, obs⟩ :=
    sha256_callable _ _ _ _ h
  rw [size] at ran access obs
  exact ⟨out, ⟨ran, steps, stable, saved, sp, pc, status, live, frame, access, obs⟩,
    output_of_digest digest⟩

end Libp2p.Reseed.ARM64
