import Requirements.EventRoomARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.EventRoom.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry ambient)
set_option linter.unusedSimpArgs false

theorem canReadDrop (memory : Memory) (address : Addr) (offset width length : Nat)
    (within : offset + width ≤ length) (readable : memory.canRead address length = true) :
    memory.canRead (address + BitVec.ofNat 64 offset) width = true := by
  induction offset generalizing address length with
  | zero =>
    change memory.canRead (address + 0#64) width = true
    rw [BitVec.add_zero]
    induction width generalizing address length with
    | zero => rfl
    | succ width ih =>
      cases length with
      | zero => omega
      | succ length =>
        have both := Bool.and_eq_true_iff.mp readable
        have perm := Bool.and_eq_true_iff.mp both.1
        have lazy := Bool.and_eq_true_iff.mp both.2
        have next : memory.canRead (address + 1) length = true :=
          Bool.and_eq_true_iff.mpr ⟨perm.2, lazy.2⟩
        have front := Bool.and_eq_true_iff.mp (ih (address + 1) length (by omega) next)
        exact Bool.and_eq_true_iff.mpr
          ⟨Bool.and_eq_true_iff.mpr ⟨perm.1, front.1⟩, Bool.and_eq_true_iff.mpr ⟨lazy.1, front.2⟩⟩
  | succ offset ih =>
    cases length with
    | zero => omega
    | succ length =>
      have both := Bool.and_eq_true_iff.mp readable
      have next : memory.canRead (address + 1) length = true :=
        Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp both.1).2, (Bool.and_eq_true_iff.mp both.2).2⟩
      have shifted := ih (address + 1) length (by omega) next
      simpa only [Nat.succ_eq_add_one, Nat.add_comm offset 1, BitVec.ofNat_add, BitVec.add_assoc] using shifted

theorem scaleWord (w : Addr) : evalBitfield .W64 .UBFM w w 60 59 = w <<< (4 : Nat) := by
  have op : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  simp [evalBitfield, op]

theorem tagNat (word : Addr) (n : Nat) (bound : n < 2 ^ 64) :
    word.toNat = n ↔ word = BitVec.ofNat 64 n := by
  constructor
  · intro tag
    exact (BitVec.ofNat_toNat 64 word).symm.trans (congrArg (BitVec.ofNat 64) tag)
  · intro tag
    rw [tag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem scaled (word : Addr) (base : Nat) :
    (word <<< (4 : Nat)) + BitVec.ofNat 64 base = BitVec.ofNat 64 (base + 16 * word.toNat) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, BitVec.mul_comm, BitVec.add_comm]
  rfl

theorem stateGrant {base : Addr} {s : State} (entry : Entry base s) {offset : Nat}
    (fit : offset + 8 ≤ (stateSize s).toNat) :
    s.mem.canRead (stateAddress s + BitVec.ofNat 64 offset) 8 = true :=
  canReadDrop s.mem (stateAddress s) offset 8 _ fit entry.stateReadable

theorem eventGrant {base : Addr} {s : State} (entry : Entry base s) {offset : Nat}
    (fit : offset + 8 ≤ (size s).toNat) :
    s.mem.canRead (eventAddress s + BitVec.ofNat 64 offset) 8 = true :=
  canReadDrop s.mem (eventAddress s) offset 8 _ fit entry.inputReadable

theorem quicGrant {base : Addr} {s : State} (entry : Entry base s) (tag : kind s = 24#64)
    {offset : Nat} (fit : offset + 8 ≤ byteListHeader) :
    s.mem.canRead (quicAddress s + BitVec.ofNat 64 offset) 8 = true := by
  obtain ⟨_, valid, _⟩ := entry.valid
  have room := valid.quic ((tagNat _ 24 (by decide)).mpr tag)
  have reads := room.reads_fit.2
  change (quicOffset s).toNat + byteListHeader ≤ (stateSize s).toNat at reads
  have readable := stateGrant entry (offset := (quicOffset s).toNat + offset) (by omega)
  unfold quicAddress at *
  simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc] using readable

theorem datagram_word {base : Addr} {s : State} (entry : Entry base s) (tag : kind s = 24#64) :
    (if size s ≤ quicSize s - 24#64 - quicUsed s then 0#64 else 0xffffffffffffffff#64) =
      result s := by
  have kindNat := (tagNat _ 24 (by decide)).mpr tag
  obtain ⟨_, valid, _⟩ := entry.valid
  have queue := valid.quic kindNat
  have alloc := queue.allocation
  have bound := queue.usedBound
  change (quicSize s).toNat = byteListHeader + quicEventCapacity at alloc
  change (quicUsed s).toNat ≤ quicEventCapacity at bound
  have first : (24#64 : Addr) ≤ quicSize s := by
    change 24 ≤ (quicSize s).toNat
    unfold byteListHeader at alloc
    omega
  have next : quicUsed s ≤ quicSize s - 24#64 := by
    change (quicUsed s).toNat ≤ (quicSize s - 24#64).toNat
    rw [BitVec.toNat_sub_of_le first]
    unfold byteListHeader at alloc
    change (quicUsed s).toNat ≤ (quicSize s).toNat - 24
    omega
  have below : size s ≤ quicSize s - 24#64 - quicUsed s ↔
      (input s).size ≤ (input s).quicSize - byteListHeader - (input s).quicUsed := by
    change (size s).toNat ≤ (quicSize s - 24#64 - quicUsed s).toNat ↔
      (size s).toNat ≤ (quicSize s).toNat - 24 - (quicUsed s).toNat
    rw [BitVec.toNat_sub_of_le next, BitVec.toNat_sub_of_le first]
    rfl
  rw [result, ← datagramFits (events := queue) kindNat]
  by_cases room : size s ≤ quicSize s - 24#64 - quicUsed s
  · simp [room, below.mp room]
  · have miss : ¬ (input s).size ≤ (input s).quicSize - byteListHeader - (input s).quicUsed :=
      fun h => room (below.mpr h)
    rw [if_neg room, if_neg miss]
    rfl

theorem atSite {base : BitVec 64} {s next final : State} {trace : List Access}
    (i : Fin 37) (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (access : accessGranted s instructions[i.val])
    {event : Access} (observed : observe s instructions[i.val] = event)
    (evaluated : (program base).evalInst instructions[i.val] s = next)
    (suffix : Retires (program base) trace next final) : Retires (program base) (event :: trace) s final := by
  rw [← observed]
  rw [← evaluated] at suffix
  refine .next (.exec running ?_ ?_ access) suffix
  · rw [pc]
    exact fetch_instruction image i
  · exact List.getElem_mem _

end Libp2p.EventRoom.ARM64
