import Models.NsMixHashRISCV64Call
import Proofs.NsMixHashPack

namespace Libp2p.NsMixHash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

theorem prepare {base : BitVec 64} {s : CPU} {before : Arm64.Memory} {transcript : BitVec 64}
    (g : Grants base s) (packed : Prepared before s transcript) :
    CallerEntry base s (Input before s transcript) 65592 := by
  unfold Input
  unfold Prepared at packed
  exact {
    layout := layout _ _ packed.sizeBound
    size64 := by change 65592 < 2 ^ 64; decide
    accessible := by change 65592 ≤ 65592; decide
    length := by unfold material; rw [message_length]; have := packed.sizeBound; omega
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
    countValue := by unfold material; rw [message_length, data, data_length]; exact packed.count
    bytes := packed.bytes
    pc := g.pc
    loaded := g.loaded
    imageAligned := g.imageAligned
    imageRead := g.imageRead
    textExecute := g.textExecute
    imageReadOnly := g.imageReadOnly
  }

theorem invoke {base : BitVec 64} {s : CPU} {before : Arm64.Memory} {transcript : BitVec 64}
    (g : Grants base s) (packed : Prepared before s transcript)
    (m : Machine) (place : CallerPlacement base s 65592) (profile : ScalarBoard m)
    (view : StateAgrees m s) :
    ∃ final out, runUntilReturn base s (callSteps (Input before s transcript).bytes.size) = some out ∧
      PermittedPath base s (callCode (Input before s transcript).bytes.size) ∧ Returned s out m final (Input before s transcript) ∧
      OutputMatches out.mem.read8 (s.reg 11)
        (blockAt before.read8 (s.reg 11)) (data before transcript) := by
  have h := prepare g packed
  obtain ⟨out,path,perms,result,frame⟩ := sha_call_path h
  have start : (s.pc-base).toNat ∈ shaStarts := by simpa [h.pc] using sha_entry_boundary
  obtain ⟨final,ran,agreement,sys⟩ := run_image path perms (call_has_return _) place.imageWindow
    h.imageAligned place.fetchExecutable (place.access_trace h) start sha_certificate profile view
  have symbolic := path.to_first_return perms (call_has_return _)
  rw [call_instruction_count] at ran symbolic
  exact ⟨final,out,symbolic,perms,⟨ran,agreement,sys,result,frame⟩,output_of_digest packed.sizeBound result.digest⟩

end Libp2p.NsMixHash.RISCV64
