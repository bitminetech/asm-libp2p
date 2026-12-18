import Models.PeerIdProtoARM64Call
import Proofs.PeerIdProtoPack

namespace Libp2p.PeerIdProto.ARM64

open Crypto.ARM64.Imported

theorem prepare {base : BitVec 64} {s : Arm64.State} {before : Arm64.Memory} {transcript : BitVec 64}
    (g : Grants base s) (packed : Prepared before s transcript) :
    CallerEntry base s (Input before s transcript) 152 := by
  unfold Input
  unfold Prepared at packed
  exact {
    layout := layout _ packed.sizeBound
    size64 := by change 152 < 2 ^ 64; decide
    accessible := by change 152 ≤ 152; decide
    headerFits := by decide
    length := by unfold material; rw [message_length]; have := packed.sizeBound; omega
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
    countValue := by unfold material; rw [message_length, data, data_length]; exact packed.count
    bytes := packed.bytes
    pc := g.pc
    running := g.running
    loaded := g.loaded
  }

theorem invoke {base : BitVec 64} {s : Arm64.State} {before : Arm64.Memory} {transcript : BitVec 64}
    (g : Grants base s) (packed : Prepared before s transcript) :
    ∃ out, Returned base s out (Input before s transcript) ∧
      DigestMatches out.mem.read8 (s.readReg64 .x1) (data before transcript) := by
  have h := prepare g packed
  obtain ⟨out, ran, steps, stable, saved, sp, pc, status, live, digest, frame, access, obs⟩ :=
    sha256_callable _ _ _ _ h
  exact ⟨out, ⟨ran, steps, stable, saved, sp, pc, status, live, frame, access, obs⟩,
    output_of_digest packed.sizeBound digest⟩

end Libp2p.PeerIdProto.ARM64
