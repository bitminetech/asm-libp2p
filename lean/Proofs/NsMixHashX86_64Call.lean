import Models.NsMixHashX86_64Call
import Proofs.NsMixHashPack

namespace Libp2p.NsMixHash.X86_64

open Crypto.X86_64

theorem prepare {base : BitVec 64} {s : X86.Cpu} {before : Arm64.Memory} {transcript : BitVec 64}
    (g : Grants base s) (packed : Prepared before s transcript) :
    CallerEntry base s (Input before s transcript) 65592 := by
  unfold Input
  unfold Prepared at packed
  exact {
    live := g.live
    pc := g.pc
    loaded := g.loaded
    layout := layout _ _ packed.sizeBound
    size64 := by change 65592 < 2 ^ 64; decide
    accessible := by change 65592 ≤ 65592; decide
    bound := by unfold material; rw [message_length]; have := packed.sizeBound; omega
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
    countWord := by unfold headerLength material; rw [message_length, data, data_length, byteView_read64, packed.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := packed.bound; omega)]
    bytes := packed.bytes
  }

theorem invoke {base : BitVec 64} {s : X86.Cpu} {before : Arm64.Memory} {transcript : BitVec 64}
    (g : Grants base s) (packed : Prepared before s transcript) :
    ∃ out, Returned base s out (Input before s transcript) ∧
      OutputMatches (byteView out.mem).read8 (s.regs.get .rsi)
        (blockAt before.read8 (s.regs.get .rsi)) (data before transcript) := by
  have h := prepare g packed
  obtain ⟨out, ran, result, obs⟩ := sha256_observed _ _ _ _ h
  exact ⟨out, ⟨ran, result, obs⟩, output_of_digest packed.sizeBound result.digest⟩

end Libp2p.NsMixHash.X86_64
