import Proofs.PeerFindARM64Control

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (write8_allPerm write8_perm)

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

theorem image_agree {base : Address} {m n : Memory} (image : HasImage base m)
    (agree : Agree n m base 196) : HasImage base n := by
  intro i
  obtain ⟨a, x, word⟩ := image i
  have h := agree.subspan (offset := 4 * i.val) (size := 4)
    (by have hi : i.val < 49 := i.isLt; omega)
  exact ⟨a, h.canExec.trans x, h.read32.trans word⟩

theorem image_write {base : Address} {m : Memory} {p : Address} (v : Address)
    (image : HasImage base m) (apart : Disjoint base 196 p 8) :
    HasImage base (m.write64 p v) :=
  image_agree image (Agree.write64 (fun _ _ => rfl) apart)

theorem canWrite_word (m : Memory) (p v a : Address) (n : Nat) :
    (m.write64 p v).canWrite a n = m.canWrite a n := by
  simp only [Memory.write64, Memory.canWrite, write8_allPerm]

def argumentEvents (base slot sp : Address) : List Event :=
  [(site base 17, []), (site base 18, [⟨slot + 16, 8, false⟩]),
   (site base 19, []), (site base 20, []), (site base 21, []), (site base 22, []),
   (site base 23, [⟨sp + 96, 8, true⟩]), (site base 24, [⟨sp + 104, 8, true⟩]),
   (site base 25, [⟨sp + 112, 8, true⟩, ⟨sp + 120, 8, true⟩]),
   (site base 26, [⟨sp + 128, 8, true⟩, ⟨sp + 136, 8, true⟩]),
   (site base 27, [⟨sp + 144, 8, true⟩]), (site base 28, []),
   (site base 29, []), (site base 30, [])]

set_option linter.unusedSimpArgs false in
theorem setup_ready {base : Address} (s : State)
    (pc : s.pc = site base 17) (live : s.status = .Running) (image : HasImage base s.mem)
    (align : s.spAligned = true)
    (read : s.mem.canRead (s.readReg64 cursor + 16#64) 8 = true)
    (writeArgs : ∀ i : Nat, 96 ≤ i → i + 8 ≤ 152 →
      s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 8 = true)
    (apart : Disjoint base 196 s.sp 152) :
    SegmentReady base s argumentsSites ∧
    eventsAt s argumentsSites = argumentEvents base (s.readReg64 cursor) s.sp ∧
    Preserved s (segment s argumentsSites) := by
  change s.mem.canRead (s.readReg64 (.gpr 21#5) + 16#64) 8 = true at read
  have disj (i : Nat) (bound : i + 8 ≤ 152) :
      Disjoint base 196 (s.sp + BitVec.ofNat 64 i) 8 :=
    fun a h k => apart a h (subspan bound k)
  have w96 := writeArgs 96 (by decide) (by decide)
  have d96 := disj 96 (by decide)
  have w104 := writeArgs 104 (by decide) (by decide)
  have d104 := disj 104 (by decide)
  have w112 := writeArgs 112 (by decide) (by decide)
  have d112 := disj 112 (by decide)
  have w120 := writeArgs 120 (by decide) (by decide)
  have d120 := disj 120 (by decide)
  have w128 := writeArgs 128 (by decide) (by decide)
  have d128 := disj 128 (by decide)
  have w136 := writeArgs 136 (by decide) (by decide)
  have d136 := disj 136 (by decide)
  have w144 := writeArgs 144 (by decide) (by decide)
  have d144 := disj 144 (by decide)
  have alignEq : (s.sp &&& 15#64 == 0#64) = true := align
  rw [preserved_iff]
  simp only [argumentsSites, SegmentReady, eventsAt, segment, Fin.val_mk,
    instruction_17, instruction_18, instruction_19, instruction_20, instruction_21,
    instruction_22, instruction_23, instruction_24, instruction_25, instruction_26,
    instruction_27, instruction_28, instruction_29, instruction_30]
  simp [effect, write, updated, evalAddrMode, accessAt, granted, AddrMode.baseReg,
    site, argumentEvents, Reg.x29, Reg.x0, Reg.x1, Reg.x4, Reg.x5, cursor, state,
    query, queryLength, inputLength, output, savedOutput, BitVec.add_assoc,
    read, image, live, pc, State.spAligned, alignEq, canWrite_word,
    w96, w104, w112, w120, w128, w136, w144]
  all_goals
    repeat' first | apply And.intro | apply image_write | assumption

end Libp2p.PeerFind.ARM64
