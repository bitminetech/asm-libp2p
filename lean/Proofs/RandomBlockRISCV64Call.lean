import Models.RandomBlockRISCV64Call
import Proofs.RandomBlockPack

namespace Libp2p.RandomBlock.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

theorem prepare {base : BitVec 64} {s : CPU} {before : Arm64.Memory} {drbg : BitVec 64}
    (g : Grants base s) (packed : Prepared before s drbg) :
    CallerEntry base s (Input before s drbg) 64 := by
  unfold Input
  unfold Prepared at packed
  exact {
    layout := layout _
    size64 := by change 64 < 2 ^ 64; decide
    accessible := by change 64 ≤ 64; decide
    length := by unfold material; rw [message_length]; decide
    messageAligned := g.messageAligned
    digestAligned := g.digestAligned
    stackAligned := g.stackAligned
    stackAvailable := g.stackAvailable
    returnAligned := g.returnAligned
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
    loaded := g.loaded
    imageAligned := g.imageAligned
    imageRead := g.imageRead
    textExecute := g.textExecute
    imageReadOnly := g.imageReadOnly
  }

theorem invoke {base : BitVec 64} {s : CPU} {before : Arm64.Memory} {drbg : BitVec 64}
    (g : Grants base s) (packed : Prepared before s drbg)
    (m : Machine) (place : CallerPlacement base s 64) (profile : ScalarBoard m)
    (view : StateAgrees m s) :
    ∃ final out, runUntilReturn base s (callSteps 40) = some out ∧
      PermittedPath base s (callCode 40) ∧ Returned s out m final (Input before s drbg) ∧
      OutputMatches out.mem.read8 (s.reg 11)
        (seedAt before.read8 drbg) := by
  have h := prepare g packed
  have size : (Input before s drbg).bytes.size = 40 := message_length _
  obtain ⟨out,path,perms,result,frame⟩ := sha_call_path h
  have start : (s.pc-base).toNat ∈ shaStarts := by simpa [h.pc] using sha_entry_boundary
  obtain ⟨final,ran,agreement,sys⟩ := run_image path perms (call_has_return _) place.imageWindow
    h.imageAligned place.fetchExecutable (place.access_trace h) start sha_certificate profile view
  have symbolic := path.to_first_return perms (call_has_return _)
  rw [call_instruction_count,size] at ran symbolic
  rw [size] at perms
  exact ⟨final,out,symbolic,perms,⟨ran,agreement,sys,result,frame⟩,output_of_digest result.digest⟩

end Libp2p.RandomBlock.RISCV64
