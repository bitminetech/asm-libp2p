import Proofs.PeerARM64Call
import Proofs.PeerReference

namespace Libp2p.Peer.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Slot.ARM64 (compare32 compare32_zero x2 x3)
open Handle.ARM64 (load write)

variable [placement : Placement]

private abbrev x9 : Reg := .gpr 9

omit placement in
theorem leaf_agree (s : State) (g : Geometry) {a : Val} {n : Nat}
    (outside : Disjoint a n (frame s) 80) :
    Agree (leafMemory s g) s.mem a n := by
  have sep : Disjoint a n (slot s 7) 8 :=
    fun addr region word => outside addr region (temporary_in_frame word)
  exact (Agree.write64 (fun _ _ => rfl) sep).trans (spent_agree s 7 outside)

omit placement in
theorem leaf_canRead (s : State) (g : Geometry) (a : Val) (n : Nat)
    (grant : s.mem.canRead a n = true) : (leafMemory s g).canRead a n = true :=
  write64_canRead _ _ _ _ _ (spent_canRead s 7 a n grant)

omit placement in
theorem leaf_canWrite (s : State) (g : Geometry) (a : Val) (n : Nat) :
    (leafMemory s g).canWrite a n = s.mem.canWrite a n := by
  refine Eq.trans ?_ (spent_canWrite s 7 a n)
  simp only [leafMemory, Memory.write64, Memory.canWrite, VarintLength.ARM64.write8_allPerm]

omit placement in
theorem cached (s : State) (g : Geometry) (i : StackWord) (savedBeforeCall : i ≠ 7) :
    (leafMemory s g).read64 (slot s i) = saved s i := by
  have agree : Agree (leafMemory s g) (spent s 7) (slot s i) 8 :=
    Agree.write64 (fun _ _ => rfl) (slot_separate s i 7 savedBeforeCall)
  exact agree.read64.trans (spent_word s i savedBeforeCall)

omit placement in
theorem raw_cached (s : State) (g : Geometry) :
    (leafMemory s g).read64 (slot s 7) = rawResult s g :=
  VarintLength.ARM64.read64_after_write64 (spent s 7) (slot s 7) (rawResult s g)

theorem leaf_wrapper {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) : HasImage base (leafMemory s g) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := e.wrapper i
  have same := (leaf_agree s g e.wrapperFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, same.canExec.trans executable, same.read32.trans word⟩

omit placement in
private theorem read32_hi (m : Memory) (p : Val) :
    (m.read32 (p + 4)).toNat = Slot.Header.live (m.read64 p) := by
  have word : m.read32 (p + 4) = (m.read64 p).extractLsb' 32 32 := by
    change (m.read8 ((p + 4#64) + 3#64) ++ m.read8 ((p + 4#64) + 2#64) ++
      m.read8 ((p + 4#64) + 1#64) ++ m.read8 ((p + 4#64) + 0#64)) =
      (m.read8 (p + 7#64) ++ m.read8 (p + 6#64) ++ m.read8 (p + 5#64) ++
        m.read8 (p + 4#64) ++ m.read8 (p + 3#64) ++ m.read8 (p + 2#64) ++
        m.read8 (p + 1#64) ++ m.read8 (p + 0#64)).extractLsb' 32 32
    simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]
    generalize m.read8 (p + 4#64) = b4, m.read8 (p + 5#64) = b5,
      m.read8 (p + 6#64) = b6, m.read8 (p + 7#64) = b7

    bv_decide
  rw [word, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  unfold Slot.Header.live
  have bound := (m.read64 p).isLt
  exact Nat.mod_eq_of_lt (by omega)

omit placement in
theorem gate_bounds {extent : Nat} {s : State} {g : Geometry} (valid : Valid extent g)
    (present : rawResult s g ≠ 0) :
    (rawResult s g).toNat + 8 ≤ extent ∧ (rawResult s g).toNat % 8 = 0 := by
  obtain ⟨_, align, fits, bound⟩ :=
    candidate_bounds valid (fun offset => headerAt s (BitVec.ofNat 64 offset)) (handle s) present
  unfold rawResult
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  exact ⟨fits, align⟩

omit placement in
private theorem address_as_nat (s : State) (g : Geometry) :
    resultAddr s g = node s + BitVec.ofNat 64 ((rawResult s g).toNat + 4) := by
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, ← BitVec.add_assoc]
  rfl

theorem gate_readable {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (present : rawResult s g ≠ 0) :
    (leafMemory s g).canRead (resultAddr s g) 4 = true := by
  have bounds := (gate_bounds e.valid present).1
  apply leaf_canRead
  rw [address_as_nat]
  exact e.stateRead32 _ (by omega)

omit placement in
theorem rejected_result {extent : Nat} {s : State} {g : Geometry} (valid : Valid extent g)
    (absent : rawResult s g = 0) : result s g = 0 := by
  unfold result
  rw [checked_result_word valid]
  exact if_pos absent

theorem gated_result {base : Val} {s : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (present : rawResult s g ≠ 0) :
    (if (leafMemory s g).read32 (resultAddr s g) = connected then rawResult s g else 0) =
      result s g := by
  have bounds := (gate_bounds e.valid present).1
  have memEq := ((leaf_agree s g e.stateFrame).subspan
    (offset := (rawResult s g).toNat + 4) (size := 4) (by omega)).read32
  rw [address_as_nat]
  rw [memEq, ← address_as_nat]
  have observation : s.mem.read32 (resultAddr s g) = connected ↔
      Slot.Header.live (headerAt s (rawResult s g)) = connected.toNat := by
    rw [← BitVec.toNat_inj]
    apply Iff.of_eq
    rw [show (s.mem.read32 (resultAddr s g)).toNat =
      Slot.Header.live (headerAt s (rawResult s g)) from read32_hi _ _]
  unfold result
  rw [checked_result_word e.valid]
  change _ = if rawResult s g = 0 then 0 else _
  simp only [if_neg present, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  change _ = if Slot.Header.live (headerAt s (rawResult s g)) = connected.toNat then rawResult s g else 0
  simp only [← observation]

omit placement in
theorem nextSite (base : Val) (i : Nat) : site base i + 4#64 = site base (i+1) := by
  simp only [site, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem loadAt (base : Val) (t : State) (p : Nat) (reg : Reg)
    (aligned : t.spAligned = true) (granted : t.mem.canRead (t.sp + BitVec.ofNat 64 p) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false reg (.Offset .sp (BitVec.ofNat 64 p))) t =
      load t reg (t.sp + BitVec.ofNat 64 p) := by
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, State.readReg64, aligned, granted, load, Memory.readSized,
    State.writeReg]

theorem loadRaw (base : Val) (t : State) (aligned : t.spAligned = true)
    (grant : t.mem.canRead (t.sp + 56) 8 = true) :
    (program base).evalInst instructions[12]! t = load t .x0 (t.sp + 56) :=
  loadAt base t 56 .x0 aligned grant

theorem loadNode (base : Val) (t : State) (aligned : t.spAligned = true)
    (grant : t.mem.canRead (t.sp + 40) 8 = true) :
    (program base).evalInst instructions[14]! t = load t x9 (t.sp + 40) :=
  loadAt base t 40 x9 aligned grant

theorem loadOutput (base : Val) (t : State) (aligned : t.spAligned = true)
    (grant : t.mem.canRead (t.sp + 48) 8 = true) :
    (program base).evalInst instructions[19]! t = load t x9 (t.sp + 48) :=
  loadAt base t 48 x9 aligned grant

theorem branchAbsent (base : Val) (t : State) :
    (program base).evalInst instructions[13]! t =
      t.setPC (if t.readReg64 .x0 = 0 then t.pc + 24 else t.pc + 4) := by
  simp [instructions, Program.evalInst, execInstWithSvc, State.readReg, State.advancePC, State.setPC, beq_iff_eq]
  split <;> rfl

theorem addOffset (base : Val) (t : State) :
    (program base).evalInst instructions[15]! t =
      write t x9 (t.readReg64 x9 + t.readReg64 .x0) := by
  change (t.writeReg64 x9 (evalAddSub .W64 .ADD (t.readReg64 x9)
    (t.readReg64 .x0 <<< 0) none).1).advancePC = _
  have add_exact (a b : Val) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
    change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
  simp only [BitVec.shiftLeft_zero, add_exact]
  rfl

theorem loadConnected (base : Val) (t : State)
    (grant : t.mem.canRead (t.readReg64 x9 + 4#64) 4 = true) :
    (program base).evalInst instructions[16]! t =
      write t x9 ((t.mem.read32 (t.readReg64 x9 + 4)).zeroExtend 64) := by
  change (program base).evalInst (.ldr .W32 .W32 false x9 (.Offset x9 4)) t = _
  simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg,
    write]

theorem compareConnected (base : Val) (t : State) :
    (program base).evalInst instructions[17]! t =
      (t.setPState (compare32 (t.readReg64 x9) 1)).advancePC := by
  change (program base).evalInst (.addSubImm .W32 .SUBS .xzr x9 1 false) t = _
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, compare32, evalAddSub,
    State.readReg, State.readReg32, State.writeReg, State.writeReg64]

theorem selectConnected (base : Val) (t : State) :
    (program base).evalInst instructions[18]! t =
      write t .x0 (if t.pstate.z then t.readReg64 .x0 else 0) := by
  change (program base).evalInst (.condSelect .W64 .CSEL .x0 .x0 .xzr .EQ) t = _
  rfl

end Libp2p.Peer.ARM64
