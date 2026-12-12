import Proofs.QConnBindARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.QConnBind.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (ambient compareFlags compare_carry write64_outside write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 12000000

private theorem observeAt {base : Addr} {initial s t : State} {b : Binding} (i : Fin 19)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s instructions[i.val])
    (event : observe s instructions[i.val] = eventAt base initial b i.val)
    (transition : effect i s = t) :
    ObservedStep (program base) s t (eventAt base initial b i.val) := by
  rw [← transition, ← instruction_effect base i s grant, ← event]
  apply ObservedStep.exec running _ (List.getElem_mem _ ) grant
  rw [pc]
  exact fetch_instruction loaded i

theorem write32_outside (m : Memory) (p a : Addr) (v : BitVec 32)
    (apart : ∀ j : Fin 4, a ≠ p + BitVec.ofNat 64 j.val) :
    (m.write32 p v).cells a = m.cells a := by
  have h0 := apart 0
  have h1 := apart 1
  have h2 := apart 2
  have h3 := apart 3
  change a ≠ p + 0#64 at h0
  change a ≠ p + 1#64 at h1
  change a ≠ p + 2#64 at h2
  change a ≠ p + 3#64 at h3
  simp only [BitVec.add_zero] at h0
  simp [Memory.write32, Memory.write8, h0, h1, h2, h3]

private theorem image_transport {base : Addr} {m n : Memory} (image : HasImage base m)
    (equal : ∀ j : Fin (4 * words.length),
      n.cells (base + BitVec.ofNat 64 j.val) = m.cells (base + BitVec.ofNat 64 j.val)) :
    HasImage base n := by
  intro i
  obtain ⟨alignment, execute, bytes⟩ := image i
  have cell (j : Fin 4) :
      n.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) =
      m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) := by
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using equal ⟨4 * i.val + j.val, by omega⟩
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change n.cells (_ + 0#64) = m.cells (_ + 0#64) at h0
  change n.cells (_ + 1#64) = m.cells (_ + 1#64) at h1
  change n.cells (_ + 2#64) = m.cells (_ + 2#64) at h2
  change n.cells (_ + 3#64) = m.cells (_ + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  exact ⟨alignment,
    by simpa [Memory.canExec, Memory.allPerm, Memory.perm, Memory.rawPerm, BitVec.add_assoc, h0, h1, h2, h3] using execute,
    by simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using bytes⟩

private theorem state_code_apart {base : Addr} {s : State} {b : Binding} (entry : Entry base s b)
    {p n : Nat} (inside : p + n ≤ b.extent) (j : Fin (4 * words.length)) (k : Fin n) :
    base + BitVec.ofNat 64 j.val ≠ stateAddr s p + BitVec.ofNat 64 k.val := by
  simpa only [stateAddr, BitVec.ofNat_add, BitVec.add_assoc] using
    (entry.codeSeparate ⟨p + k.val, by omega⟩ j).symm

private theorem afterHandleRead (s : State) (b : Binding) {offset : Nat} (header : offset + 8 ≤ 2008) :
    (s.mem.write64 (handleAddr s b) b.handle).read64 (stateAddr s offset) =
      s.mem.read64 (stateAddr s offset) ∧
    (s.mem.write64 (handleAddr s b) b.handle).canRead (stateAddr s offset) 8 =
      s.mem.canRead (stateAddr s offset) 8 := by
  have beginTable := b.layout.connections.startAfterHeader
  have handleEnd := (handle_fits b.layout b.inTable).1
  have last := b.layout.mapFits
  have extent := b.extent_fits
  have off (j k : Fin 8) :
      stateAddr s offset + BitVec.ofNat 64 j.val ≠ handleAddr s b + BitVec.ofNat 64 k.val := by
    intro eq
    unfold handleAddr stateAddr at eq
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have wordsEqual := congrArg (fun v : Addr => v - s.readReg64 .x0) eq
    change (_ - s.readReg64 .x0) = (_ - s.readReg64 .x0) at wordsEqual
    rw [BitVec.add_comm (s.readReg64 .x0), BitVec.add_sub_cancel,
      BitVec.add_comm (s.readReg64 .x0), BitVec.add_sub_cancel] at wordsEqual
    have nats := congrArg BitVec.toNat wordsEqual
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset + j.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show handleOffset b.geometry b.index + k.val < 2^64 by omega)] at nats
    unfold handleOffset at nats
    omega
  have cell (j : Fin 8) := write64_outside s.mem (handleAddr s b)
    (stateAddr s offset + BitVec.ofNat 64 j.val) b.handle (off j)
  have h0 := cell 0
  change (s.mem.write64 (handleAddr s b) b.handle).cells (stateAddr s offset + 0#64) =
    s.mem.cells (stateAddr s offset + 0#64) at h0
  have h1 := cell 1
  change (s.mem.write64 (handleAddr s b) b.handle).cells (stateAddr s offset + 1#64) =
    s.mem.cells (stateAddr s offset + 1#64) at h1
  have h2 := cell 2
  change (s.mem.write64 (handleAddr s b) b.handle).cells (stateAddr s offset + 2#64) =
    s.mem.cells (stateAddr s offset + 2#64) at h2
  have h3 := cell 3
  change (s.mem.write64 (handleAddr s b) b.handle).cells (stateAddr s offset + 3#64) =
    s.mem.cells (stateAddr s offset + 3#64) at h3
  have h4 := cell 4
  change (s.mem.write64 (handleAddr s b) b.handle).cells (stateAddr s offset + 4#64) =
    s.mem.cells (stateAddr s offset + 4#64) at h4
  have h5 := cell 5
  change (s.mem.write64 (handleAddr s b) b.handle).cells (stateAddr s offset + 5#64) =
    s.mem.cells (stateAddr s offset + 5#64) at h5
  have h6 := cell 6
  change (s.mem.write64 (handleAddr s b) b.handle).cells (stateAddr s offset + 6#64) =
    s.mem.cells (stateAddr s offset + 6#64) at h6
  have h7 := cell 7
  change (s.mem.write64 (handleAddr s b) b.handle).cells (stateAddr s offset + 7#64) =
    s.mem.cells (stateAddr s offset + 7#64) at h7
  simp only [BitVec.add_zero] at h0
  constructor
  · simp [Memory.read64, Memory.read8, h0, h1, h2, h3, h4, h5, h6, h7]
  · simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.rawPerm, Memory.isLazyFree,
      BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]

private theorem write64_perms (m : Memory) (p q : Addr) (x : Addr) (perm : Option Perm → Bool) (n : Nat) :
    (m.write64 p x).allPerm perm q n = m.allPerm perm q n := by
  simp [Memory.write64, write8_allPerm]

private theorem write32_perms (m : Memory) (p q : Addr) (x : BitVec 32) (perm : Option Perm → Bool) (n : Nat) :
    (m.write32 p x).allPerm perm q n = m.allPerm perm q n := by
  simp [Memory.write32, write8_allPerm]

private theorem shiftedKey (b : Binding) (state : Addr) :
    state + BitVec.ofNat 64 b.map + (BitVec.ofNat 64 b.key <<< (2 : Nat)) =
      state + BitVec.ofNat 64 (mapOffset b.map b.handle) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  exact b.mapAddress state

private theorem truncated (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

private theorem targetBranch {s : State} {b : Binding}
    (flags : s.pstate = compareFlags (BitVec.ofNat 64 b.key) (BitVec.ofNat 64 b.geometry.count)) :
    effect 7 s = if b.key < b.geometry.count then s.advancePC else s.setPC (s.pc + 40#64) := by
  change (if s.pstate.c then s.setPC (s.pc + 40#64) else s.advancePC) = _
  rw [flags, compare_carry]
  by_cases within : b.key < b.geometry.count
  · have nat := b.compareKey.mpr within
    simp only [within, if_pos, show ¬ (BitVec.ofNat 64 b.geometry.count).toNat ≤ (BitVec.ofNat 64 b.key).toNat by omega, decide_false, Bool.false_eq_true, if_false]
  · have nat : ¬ (BitVec.ofNat 64 b.key).toNat < (BitVec.ofNat 64 b.geometry.count).toNat :=
      fun lt => within (b.compareKey.mp lt)
    simp only [within, if_false, show (BitVec.ofNat 64 b.geometry.count).toNat ≤ (BitVec.ofNat 64 b.key).toNat by omega, decide_true, if_true]

private theorem image_after_handle {base : Addr} {s : State} {b : Binding} (entry : Entry base s b) :
    HasImage base (s.mem.write64 (handleAddr s b) b.handle) := by
  apply image_transport entry.loaded
  intro i
  apply write64_outside
  intro j
  have h := (handle_fits b.layout b.inTable).1
  have m := b.layout.mapFits
  exact state_code_apart entry (by omega) i j

private theorem image_after_map {base : Addr} {s : State} {b : Binding} (entry : Entry base s b)
    (within : b.key < b.geometry.count) :
    HasImage base ((s.mem.write64 (handleAddr s b) b.handle).write32 (mapAddr s b) (BitVec.ofNat 32 b.index)) := by
  apply image_transport (image_after_handle entry)
  intro i
  apply write32_outside
  intro j
  exact state_code_apart entry (map_fits b.layout within).1 i j

/-- Executes the linked leaf to its original return address, with the ordered access trace. -/
theorem executes (base : Addr) (s : State) (b : Binding) (entry : Entry base s b) :
    ∃ final, Retires (program base) (callTrace base s b) s final ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧
      final.status = s.status ∧ final.trace = s.trace ∧ final.mem = referenceMemory s b ∧
      ambient final = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 2#5, 3#5, 4#5] →
        final.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let a0 := s
  let a1 := write a0 x2 b.handle
  let a2 := write a1 x3 (BitVec.ofNat 64 b.slot)
  let a3 := write a2 x4 (s.readReg64 .x0 + BitVec.ofNat 64 b.slot)
  let a4 := (a3.setMem (s.mem.write64 (handleAddr s b) b.handle)).advancePC
  let a5 := write a4 x2 (BitVec.ofNat 64 b.key)
  let a6 := write a5 x4 (BitVec.ofNat 64 b.geometry.count)
  let a7 := (a6.setPState (compareFlags (BitVec.ofNat 64 b.key) (BitVec.ofNat 64 b.geometry.count))).advancePC
  have handlePerm : ∀ (q : Addr) (perm : Option Perm → Bool) (n : Nat),
      a4.mem.allPerm perm q n = s.mem.allPerm perm q n :=
    fun q perm n => write64_perms s.mem (handleAddr s b) q b.handle perm n
  have readCount : a5.mem.canRead (stateAddr s Conn.stateCountField) 8 = true := by
    change (s.mem.write64 (handleAddr s b) b.handle).canRead (stateAddr s Conn.stateCountField) 8 = true
    rw [(afterHandleRead s b (by decide)).2]
    exact entry.countReadable
  have readStart : a5.mem.canRead (stateAddr s Conn.stateStartField) 8 = true := by
    change (s.mem.write64 (handleAddr s b) b.handle).canRead (stateAddr s Conn.stateStartField) 8 = true
    rw [(afterHandleRead s b (by decide)).2]
    exact entry.startReadable
  have readMap : a5.mem.canRead (stateAddr s mapField) 8 = true := by
    change (s.mem.write64 (handleAddr s b) b.handle).canRead (stateAddr s mapField) 8 = true
    rw [(afterHandleRead s b (by decide)).2]
    exact entry.mapReadable
  have pc0 : a0.pc = base + 0#64 := by simpa using entry.pc
  have loadedHandle : HasImage base a4.mem := image_after_handle entry
  have step0 : effect 0 a0 = a1 := by
    change write a0 x2 (s.mem.read64 (inputAddr s handleField)) = _
    rw [entry.handleWord]
  have step1 : effect 1 a1 = a2 := by
    change write a1 x3 (s.mem.read64 (inputAddr s slotField)) = _
    rw [entry.slotWord]
  have step2 : effect 2 a2 = a3 := rfl
  have step3 : effect 3 a3 = a4 := by
    change store a3 (s.readReg64 .x0 + BitVec.ofNat 64 b.slot + 1664#64) b.handle = _
    rw [b.handleAddress]
    rfl
  have step4 : effect 4 a4 = a5 := by
    change write a4 x2 (lowWord b.handle) = _
    rw [lowWord, b.keyWord]
  have step5 : effect 5 a5 = a6 := by
    change write a5 x4 ((s.mem.write64 (handleAddr s b) b.handle).read64 (stateAddr s Conn.stateCountField)) = _
    rw [(afterHandleRead s b (by decide)).1, entry.countWord]
  have step6 : effect 6 a6 = a7 := rfl
  have pc1 : a1.pc = base + 4#64 := by
    change a0.pc + 4#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.pc = base + 8#64 := by
    change a1.pc + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.pc = base + 12#64 := by
    change a2.pc + 4#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.pc = base + 16#64 := by
    change a3.pc + 4#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.pc = base + 20#64 := by
    change a4.pc + 4#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : a6.pc = base + 24#64 := by
    change a5.pc + 4#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : a7.pc = base + 28#64 := by
    change a6.pc + 4#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have o0 := observeAt 0 (initial := s) (b := b) (s := a0) (t := a1)
    (by exact entry.loaded) (by exact entry.running) pc0
    (by exact entry.handleReadable) (by
      change (a0.pc, _) = (base + 0#64, _)
      rw [pc0]
      rfl
    ) step0
  have o1 := observeAt 1 (initial := s) (b := b) (s := a1) (t := a2)
    (by exact entry.loaded) (by exact entry.running) pc1
    (by exact entry.slotReadable) (by
      change (a1.pc, _) = (base + 4#64, _)
      rw [pc1]
      rfl
    ) step1
  have o2 := observeAt 2 (initial := s) (b := b) (s := a2) (t := a3)
    (by exact entry.loaded) (by exact entry.running) pc2
    (by trivial) (by
      change (a2.pc, _) = (base + 8#64, _)
      rw [pc2]
      rfl
    ) step2
  have o3 := observeAt 3 (initial := s) (b := b) (s := a3) (t := a4)
    (by exact entry.loaded) (by exact entry.running) pc3
    (by change s.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 b.slot + 1664#64) 8 = true; rw [b.handleAddress]; exact entry.handleWritable) (by
      change (a3.pc, _) = (base + 12#64, _)
      rw [pc3]
      change (_, some (true, s.readReg64 .x0 + BitVec.ofNat 64 b.slot + 1664#64, 8)) = _; rw [b.handleAddress]; rfl
    ) step3
  have o4 := observeAt 4 (initial := s) (b := b) (s := a4) (t := a5)
    (by exact loadedHandle) (by exact entry.running) pc4
    (by trivial) (by
      change (a4.pc, _) = (base + 16#64, _)
      rw [pc4]
      rfl
    ) step4
  have o5 := observeAt 5 (initial := s) (b := b) (s := a5) (t := a6)
    (by exact loadedHandle) (by exact entry.running) pc5
    (by exact readCount) (by
      change (a5.pc, _) = (base + 20#64, _)
      rw [pc5]
      rfl
    ) step5
  have o6 := observeAt 6 (initial := s) (b := b) (s := a6) (t := a7)
    (by exact loadedHandle) (by exact entry.running) pc6
    (by trivial) (by
      change (a6.pc, _) = (base + 24#64, _)
      rw [pc6]
      rfl
    ) step6

  by_cases within : b.key < b.geometry.count
  · let a8 := a7.advancePC
    let a9 := write a8 x4 (BitVec.ofNat 64 b.geometry.start)
    let a10 := write a9 x3 (BitVec.ofNat 64 b.slot - BitVec.ofNat 64 b.geometry.start)
    let a11 := write a10 x3 ((BitVec.ofNat 64 b.slot - BitVec.ofNat 64 b.geometry.start) >>> (4 : Nat))
    let a12 := write a11 x4 0x8fd9
    let a13 := write a12 x4 0xd8fd8fd9
    let a14 := write a13 x3 ((BitVec.ofNat 32 b.index).setWidth 64)
    let a15 := write a14 x4 (BitVec.ofNat 64 b.map)
    let a16 := write a15 x4 (s.readReg64 .x0 + BitVec.ofNat 64 b.map)
    let a17 := (a16.setMem (a16.mem.write32 (mapAddr s b) (BitVec.ofNat 32 b.index))).advancePC
    let a18 := write a17 .x0 0
    let a19 := a18.setPC (s.readReg64 .lr)
    have step7 : effect 7 a7 = a8 := by
      rw [targetBranch (s := a7) (b := b) rfl, if_pos within]
    have step8 : effect 8 a8 = a9 := by
      change write a8 x4 ((s.mem.write64 (handleAddr s b) b.handle).read64 (stateAddr s Conn.stateStartField)) = _
      rw [(afterHandleRead s b (by decide)).1, entry.startWord]
    have step9 : effect 9 a9 = a10 := rfl
    have step10 : effect 10 a10 = a11 := rfl
    have step11 : effect 11 a11 = a12 := rfl
    have step12 : effect 12 a12 = a13 := by
      change write a12 x4 (lowWord ((lowWord 0x8fd9#64 &&& 0xffffffff0000ffff#64) ||| 0xd8fd0000#64)) = _
      rw [show lowWord ((lowWord 0x8fd9#64 &&& 0xffffffff0000ffff#64) ||| 0xd8fd0000#64) = 0xd8fd8fd9#64 by decide +kernel]
      rfl
    have step13 : effect 13 a13 = a14 := by
      change write a13 x3 ((quotientWord (BitVec.ofNat 64 b.slot - BitVec.ofNat 64 b.geometry.start)).setWidth 64) = _
      rw [b.slotIndexWord]
    have step14 : effect 14 a14 = a15 := by
      change write a14 x4 ((s.mem.write64 (handleAddr s b) b.handle).read64 (stateAddr s mapField)) = _
      rw [(afterHandleRead s b (by decide)).1, entry.mapWord]
    have step15 : effect 15 a15 = a16 := rfl
    have step16 : effect 16 a16 = a17 := by
      change (a16.setMem (a16.mem.write32
        (s.readReg64 .x0 + BitVec.ofNat 64 b.map + (BitVec.ofNat 64 b.key <<< (2 : Nat)))
        (((BitVec.ofNat 32 b.index).setWidth 64).setWidth 32))).advancePC = _
      rw [shiftedKey b, truncated]
      rfl
    have step17 : effect 17 a17 = a18 := rfl
    have step18 : effect 18 a18 = a19 := rfl
    have mapGrant : a16.mem.canWrite (mapAddr s b) 4 = true := by
      change a4.mem.canWrite (mapAddr s b) 4 = true
      simpa only [Memory.canWrite, handlePerm] using entry.mapWritable within
    have loadedMap : HasImage base a17.mem := image_after_map entry within
    have pc8 : a8.pc = base + 32#64 := by
      change a7.pc + 4#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have pc9 : a9.pc = base + 36#64 := by
      change a8.pc + 4#64 = _
      rw [pc8, BitVec.add_assoc]
      rfl
    have pc10 : a10.pc = base + 40#64 := by
      change a9.pc + 4#64 = _
      rw [pc9, BitVec.add_assoc]
      rfl
    have pc11 : a11.pc = base + 44#64 := by
      change a10.pc + 4#64 = _
      rw [pc10, BitVec.add_assoc]
      rfl
    have pc12 : a12.pc = base + 48#64 := by
      change a11.pc + 4#64 = _
      rw [pc11, BitVec.add_assoc]
      rfl
    have pc13 : a13.pc = base + 52#64 := by
      change a12.pc + 4#64 = _
      rw [pc12, BitVec.add_assoc]
      rfl
    have pc14 : a14.pc = base + 56#64 := by
      change a13.pc + 4#64 = _
      rw [pc13, BitVec.add_assoc]
      rfl
    have pc15 : a15.pc = base + 60#64 := by
      change a14.pc + 4#64 = _
      rw [pc14, BitVec.add_assoc]
      rfl
    have pc16 : a16.pc = base + 64#64 := by
      change a15.pc + 4#64 = _
      rw [pc15, BitVec.add_assoc]
      rfl
    have pc17 : a17.pc = base + 68#64 := by
      change a16.pc + 4#64 = _
      rw [pc16, BitVec.add_assoc]
      rfl
    have pc18 : a18.pc = base + 72#64 := by
      change a17.pc + 4#64 = _
      rw [pc17, BitVec.add_assoc]
      rfl
    have o7 := observeAt 7 (initial := s) (b := b) (s := a7) (t := a8)
      (by exact loadedHandle) (by exact entry.running) pc7
      (by trivial) (by
        change (a7.pc, _) = (base + 28#64, _)
        rw [pc7]
        rfl
      ) step7
    have o8 := observeAt 8 (initial := s) (b := b) (s := a8) (t := a9)
      (by exact loadedHandle) (by exact entry.running) pc8
      (by exact readStart) (by
        change (a8.pc, _) = (base + 32#64, _)
        rw [pc8]
        rfl
      ) step8
    have o9 := observeAt 9 (initial := s) (b := b) (s := a9) (t := a10)
      (by exact loadedHandle) (by exact entry.running) pc9
      (by trivial) (by
        change (a9.pc, _) = (base + 36#64, _)
        rw [pc9]
        rfl
      ) step9
    have o10 := observeAt 10 (initial := s) (b := b) (s := a10) (t := a11)
      (by exact loadedHandle) (by exact entry.running) pc10
      (by trivial) (by
        change (a10.pc, _) = (base + 40#64, _)
        rw [pc10]
        rfl
      ) step10
    have o11 := observeAt 11 (initial := s) (b := b) (s := a11) (t := a12)
      (by exact loadedHandle) (by exact entry.running) pc11
      (by trivial) (by
        change (a11.pc, _) = (base + 44#64, _)
        rw [pc11]
        rfl
      ) step11
    have o12 := observeAt 12 (initial := s) (b := b) (s := a12) (t := a13)
      (by exact loadedHandle) (by exact entry.running) pc12
      (by trivial) (by
        change (a12.pc, _) = (base + 48#64, _)
        rw [pc12]
        rfl
      ) step12
    have o13 := observeAt 13 (initial := s) (b := b) (s := a13) (t := a14)
      (by exact loadedHandle) (by exact entry.running) pc13
      (by trivial) (by
        change (a13.pc, _) = (base + 52#64, _)
        rw [pc13]
        rfl
      ) step13
    have o14 := observeAt 14 (initial := s) (b := b) (s := a14) (t := a15)
      (by exact loadedHandle) (by exact entry.running) pc14
      (by exact readMap) (by
        change (a14.pc, _) = (base + 56#64, _)
        rw [pc14]
        rfl
      ) step14
    have o15 := observeAt 15 (initial := s) (b := b) (s := a15) (t := a16)
      (by exact loadedHandle) (by exact entry.running) pc15
      (by trivial) (by
        change (a15.pc, _) = (base + 60#64, _)
        rw [pc15]
        rfl
      ) step15
    have o16 := observeAt 16 (initial := s) (b := b) (s := a16) (t := a17)
      (by exact loadedHandle) (by exact entry.running) pc16
      (by change a16.mem.canWrite (s.readReg64 .x0 + BitVec.ofNat 64 b.map + (BitVec.ofNat 64 b.key <<< (2 : Nat))) 4 = true; rw [shiftedKey b]; exact mapGrant) (by
        change (a16.pc, _) = (base + 64#64, _)
        rw [pc16]
        change (_, some (true, s.readReg64 .x0 + BitVec.ofNat 64 b.map + (BitVec.ofNat 64 b.key <<< (2 : Nat)), 4)) = _; rw [shiftedKey b]; rfl
      ) step16
    have o17 := observeAt 17 (initial := s) (b := b) (s := a17) (t := a18)
      (by exact loadedMap) (by exact entry.running) pc17
      (by trivial) (by
        change (a17.pc, _) = (base + 68#64, _)
        rw [pc17]
        rfl
      ) step17
    have o18 := observeAt 18 (initial := s) (b := b) (s := a18) (t := a19)
      (by exact loadedMap) (by exact entry.running) pc18
      (by trivial) (by
        change (a18.pc, _) = (base + 72#64, _)
        rw [pc18]
        rfl
      ) step18

    refine ⟨a19, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · have pathEq : path b = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by
        simp only [path, Binding.writesMap, within, decide_true, if_true]
        rfl
      rw [callTrace, pathEq]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o8 (.next o9 (.next o10 (.next o11 (.next o12 (.next o13 (.next o14 (.next o15 (.next o16 (.next o17 (.next o18 (.done a19)))))))))))))))))))
    · change (s.mem.write64 (handleAddr s b) b.handle).write32 (mapAddr s b) (BitVec.ofNat 32 b.index) = referenceMemory s b
      simp [referenceMemory, mapUpdate, mapAddr, show handleSlot b.handle < b.geometry.count from within]
    · intro i hi
      have h0 : i ≠ 0#5 := fun eq => hi (by simp [eq])
      have h2 : i ≠ 2#5 := fun eq => hi (by simp [eq])
      have h3 : i ≠ 3#5 := fun eq => hi (by simp [eq])
      have h4 : i ≠ 4#5 := fun eq => hi (by simp [eq])
      simp [a19, a18, a17, a16, a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, a0,
        write, State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setPState,
        State.setMem, RegFile.read, RegFile.write, x2, x3, x4, Reg.x0, h0, h2, h3, h4]
  · let a17 := a7.setPC (a7.pc + 40#64)
    let a18 := write a17 .x0 0
    let a19 := a18.setPC (s.readReg64 .lr)
    have step7 : effect 7 a7 = a17 := by
      rw [targetBranch (s := a7) (b := b) rfl, if_neg within]
    have step17 : effect 17 a17 = a18 := rfl
    have step18 : effect 18 a18 = a19 := rfl
    have pc17 : a17.pc = base + 68#64 := by
      change a7.pc + 40#64 = _
      rw [pc7, BitVec.add_assoc]
      rfl
    have pc18 : a18.pc = base + 72#64 := by
      change a17.pc + 4#64 = _
      rw [pc17, BitVec.add_assoc]
      rfl
    have o7 := observeAt 7 (initial := s) (b := b) (s := a7) (t := a17)
      (by exact loadedHandle) (by exact entry.running) pc7
      (by trivial) (by
        change (a7.pc, _) = (base + 28#64, _)
        rw [pc7]
        rfl
      ) step7
    have o17 := observeAt 17 (initial := s) (b := b) (s := a17) (t := a18)
      (by exact loadedHandle) (by exact entry.running) pc17
      (by trivial) (by
        change (a17.pc, _) = (base + 68#64, _)
        rw [pc17]
        rfl
      ) step17
    have o18 := observeAt 18 (initial := s) (b := b) (s := a18) (t := a19)
      (by exact loadedHandle) (by exact entry.running) pc18
      (by trivial) (by
        change (a18.pc, _) = (base + 72#64, _)
        rw [pc18]
        rfl
      ) step18

    refine ⟨a19, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · have pathEq : path b = [0, 1, 2, 3, 4, 5, 6, 7, 17, 18] := by
        simp only [path, Binding.writesMap, within, decide_false, Bool.false_eq_true, if_false]
        rfl
      rw [callTrace, pathEq]
      exact .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.next o5 (.next o6 (.next o7 (.next o17 (.next o18 (.done a19))))))))))
    · change s.mem.write64 (handleAddr s b) b.handle = referenceMemory s b
      simp [referenceMemory, mapUpdate, show ¬ handleSlot b.handle < b.geometry.count from within]
    · intro i hi
      have h0 : i ≠ 0#5 := fun eq => hi (by simp [eq])
      have h2 : i ≠ 2#5 := fun eq => hi (by simp [eq])
      have h3 : i ≠ 3#5 := fun eq => hi (by simp [eq])
      have h4 : i ≠ 4#5 := fun eq => hi (by simp [eq])
      simp [a19, a18, a17, a7, a6, a5, a4, a3, a2, a1, a0,
        write, State.readReg64, State.writeReg64, State.advancePC, State.setPC, State.setPState,
        State.setMem, RegFile.read, RegFile.write, x2, x3, x4, Reg.x0, h0, h2, h3, h4]

end Libp2p.QConnBind.ARM64
