import Proofs.GossipInReadyX86_64Between

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def recordAddr (s : Cpu) := stateAddr s + BitVec.ofNat 64 (input s).peerOffset

def recorded (base : Addr) (s : Cpu) :=
  (peerMemory base s).writeSize .q (input s).inboundAddress (input s).streamIndex

theorem flagsAddr (s : Cpu) : recordAddr s + 72#64 = (input s).flagsAddress := by
  unfold recordAddr Input.flagsAddress address peerFlagsField
  rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem inboundAddr (s : Cpu) : recordAddr s + 88#64 = (input s).inboundAddress := by
  unfold recordAddr Input.inboundAddress address peerInboundField
  rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl

theorem separate (s : Cpu) : Disjoint (input s).flagsAddress 8 (input s).inboundAddress 8 := by
  rw [← flagsAddr, ← inboundAddr]
  rintro p ⟨i, hi, h⟩ ⟨j, hj, k⟩
  have eq := h.symm.trans k
  rw [BitVec.add_assoc, BitVec.add_assoc] at eq
  have val := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp eq)
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at val
  omega

theorem savedOffset (base : Addr) (s : Cpu) :
    (peerMemory base s).readSize .q (slot s 5) = BitVec.ofNat 64 (input s).peerOffset :=
  readSize_writeSize_q _ _ _

theorem savedBase (base : Addr) (s : Cpu) :
    (peerMemory base s).readSize .q (localStack s) = stateAddr s := by
  have eq : localStack s = slot s 1 := by simpa using local_slot s 0
  rw [eq]
  exact frame_read base s 7 [] ((frameWrites base s).drop 1) 1 (stateAddr s) rfl
    (by simp [frameWrites])

theorem savedIndex (base : Addr) (s : Cpu) :
    (peerMemory base s).readSize .q (slot s 3) = (input s).streamIndex :=
  frame_read base s 7 ((frameWrites base s).take 3) ((frameWrites base s).drop 4) 3
    (input s).streamIndex rfl (by simp [frameWrites])

theorem originalFlags {rights base s} (e : Entry rights base s) :
    (recorded base s).readSize .q (input s).flagsAddress = (input s).read (input s).flagsAddress := by
  rw [recorded, readWord_disjoint _ _ _ _ (separate s)]
  exact read_subspan (frame_agree base s 7 e.stateFrame) (peerFieldsWithin e.layout).1

theorem keepRecorded {rights base s} (e : Entry rights base s) {p : Addr} {n : Nat}
    (apart : Disjoint (stateAddr s) (input s).bytes p n) :
    Agree (recorded base s) (peerMemory base s) p n :=
  (show Agree (peerMemory base s) (peerMemory base s) p n from fun _ _ => rfl).writeWord
    (fun a h w => apart a (subspan (peerFieldsWithin e.layout).2 w) h)

theorem finalForm (base : Addr) (s : Cpu) : finalMemory base s =
    (recorded base s).writeSize .q (input s).flagsAddress
      (resetNegotiation ((input s).read (input s).flagsAddress)) := by
  simp only [finalMemory, Input.updates, List.foldl_cons, List.foldl_nil, recorded]

theorem keepFinal {rights base s} (e : Entry rights base s) {p : Addr} {n : Nat}
    (apart : Disjoint (stateAddr s) (input s).bytes p n) :
    Agree (finalMemory base s) (peerMemory base s) p n := by
  rw [finalForm]
  exact (keepRecorded e apart).writeWord (fun a h w => apart a (subspan (peerFieldsWithin e.layout).1 w) h)

theorem returnSlot (s : Cpu) : s.regs.rsp = slot s 6 :=
  (BitVec.sub_add_cancel s.regs.rsp 48#64).symm

theorem returnWord {rights base s} (e : Entry rights base s) :
    (finalMemory base s).readSize .q s.regs.rsp = callerReturn s := by
  unfold callerReturn
  rw [returnSlot]
  have apart : Disjoint (stateAddr s) (input s).bytes (slot s 6) 8 :=
    fun a inside stack => e.stateFrame a inside (slot_frame s 6 (by decide) stack)
  rw [(keepFinal e apart).readWord]
  simp only [peerMemory, peerSetupMemory, streamMemory, streamSetupMemory, savedMemory]
  rw [readWord_disjoint _ (slot s 6) (slot s 5) _ (slot_disjoint (s := s) 6 5 (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 0) _ (slot_disjoint (s := s) 6 0 (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 4) _ (slot_disjoint (s := s) 6 4 (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 3) _ (slot_disjoint (s := s) 6 3 (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 0) _ (slot_disjoint (s := s) 6 0 (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 2) _ (slot_disjoint (s := s) 6 2 (by decide)),
    readWord_disjoint _ (slot s 6) (slot s 1) _ (slot_disjoint (s := s) 6 1 (by decide))]

theorem recordedImage {rights base s} (e : Entry rights base s) :
    HasImage base (recorded base s) :=
  image_agree (keepRecorded e e.stateImage) (wrapper_loaded e 7)

theorem finalImage {rights base s} (e : Entry rights base s) : HasImage base (finalMemory base s) :=
  image_agree (keepFinal e e.stateImage) (wrapper_loaded e 7)

end Libp2p.GossipInReady.X86_64
