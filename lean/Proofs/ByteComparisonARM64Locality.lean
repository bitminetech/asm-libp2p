import Proofs.ByteComparisonARM64Invocation
import Proofs.ByteEqualityARM64Locality

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event DataAccess)
open VarintLength.ARM64 (patchState canRead_patch read64_patch write64_commute_patch write8_allPerm)
open Copy.ARM64 (disjoint Spares)

private theorem load_local (base : Address) (s : State) (peer : Address) (v : BitVec 8)
    (a b : Reg) (offset : Address)
    (low : ∀ i : Fin 8, s.readReg64 .x0 + offset + BitVec.ofNat 64 i.val ≠ peer)
    (high : ∀ i : Fin 8, s.readReg64 .x0 + offset + 8#64 + BitVec.ofNat 64 i.val ≠ peer) :
    let inst := Instr.ldp .W64 false a b (.Offset .x0 offset)
    (program base).evalInst inst (patchState s peer v) =
      patchState ((program base).evalInst inst s) peer v := by
  have pa := canRead_patch s.mem (s.readReg64 .x0 + offset) peer v low
  have pb := canRead_patch s.mem (s.readReg64 .x0 + offset + 8#64) peer v high
  have va := read64_patch s.mem (s.readReg64 .x0 + offset) peer v low
  have vb := read64_patch s.mem (s.readReg64 .x0 + offset + 8#64) peer v high
  change _ = _
  simp only [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.readSized, MemWidth.bytes, State.writeReg]
  have addr : (patchState s peer v).readReg64 .x0 = s.readReg64 .x0 := rfl
  have mem : (patchState s peer v).mem = s.mem.write8 peer v := rfl
  simp only [Bool.false_eq_true, if_false, addr, mem, pa, pb, va, vb]
  by_cases fault : (!(s.mem.canRead (s.readReg64 .x0 + offset) 8 &&
      s.mem.canRead (s.readReg64 .x0 + offset + 8#64) 8)) = true
  · rw [if_pos fault, if_pos fault]
    rfl
  · rw [if_neg fault, if_neg fault]
    rfl

private theorem restore_local (base : Address) (s : State) (peer : Address) (v : BitVec 8)
    (low : ∀ i : Fin 8, s.sp + BitVec.ofNat 64 i.val ≠ peer)
    (high : ∀ i : Fin 8, s.sp + 8#64 + BitVec.ofNat 64 i.val ≠ peer) :
    (program base).evalInst instructions[21]! (patchState s peer v) =
      patchState ((program base).evalInst instructions[21]! s) peer v := by
  have pa := canRead_patch s.mem s.sp peer v low
  have pb := canRead_patch s.mem (s.sp + 8#64) peer v high
  have va := read64_patch s.mem s.sp peer v low
  have vb := read64_patch s.mem (s.sp + 8#64) peer v high
  change (program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 16)) (patchState s peer v) =
    patchState ((program base).evalInst (.ldp .W64 false .x29 .lr (.PostIndex .sp 16)) s) peer v
  simp only [Program.evalInst, execInstWithSvc, execLdp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.readSized, MemWidth.bytes, State.writeReg]
  have addr : (patchState s peer v).readReg64 .sp = s.sp := rfl
  have addr' : s.readReg64 .sp = s.sp := rfl
  have aligned : (patchState s peer v).spAligned = s.spAligned := rfl
  have mem : (patchState s peer v).mem = s.mem.write8 peer v := rfl
  simp only [Bool.false_eq_true, if_false, addr, addr', aligned, mem, pa, pb, va, vb]
  by_cases alignment : (!s.spAligned) = true
  · rw [if_pos alignment, if_pos alignment]
    rfl
  · rw [if_neg alignment, if_neg alignment]
    by_cases fault : (!(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8#64) 8)) = true
    · rw [if_pos fault, if_pos fault]
      rfl
    · rw [if_neg fault, if_neg fault]
      rfl

private theorem spill_local (base : Address) (s : State) (peer : Address) (v : BitVec 8)
    (low : ∀ i : Fin 8, peer ≠ frameBase s + BitVec.ofNat 64 i.val)
    (high : ∀ i : Fin 8, peer ≠ frameBase s + 8#64 + BitVec.ofNat 64 i.val) :
    (program base).evalInst instructions[0]! (patchState s peer v) =
      patchState ((program base).evalInst instructions[0]! s) peer v := by
  have comm0 := write64_commute_patch s.mem (frameBase s) peer (s.readReg64 .x29) v low
  have comm1 := write64_commute_patch (s.mem.write64 (frameBase s) (s.readReg64 .x29))
    (frameBase s + 8#64) peer (s.readReg64 .lr) v high
  change (program base).evalInst (.stp .W64 .x29 .lr (.PreIndex .sp (-16))) (patchState s peer v) =
    patchState ((program base).evalInst (.stp .W64 .x29 .lr (.PreIndex .sp (-16))) s) peer v
  simp only [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.writeSized, MemWidth.bytes]
  have addr : (patchState s peer v).readReg64 .sp = s.sp := rfl
  have addr' : s.readReg64 .sp = s.sp := rfl
  have aligned : (patchState s peer v).spAligned = s.spAligned := rfl
  have mem : (patchState s peer v).mem = s.mem.write8 peer v := rfl
  simp only [addr, addr', aligned, mem, Memory.canWrite, write8_allPerm]
  by_cases alignment : (!s.spAligned) = true
  · rw [if_pos alignment, if_pos alignment]
    rfl
  · rw [if_neg alignment, if_neg alignment]
    let granted := s.mem.allPerm (fun p => p.w && !p.x) (frameBase s) 8 &&
      s.mem.allPerm (fun p => p.w && !p.x) (frameBase s + 8#64) 8
    change (if (!granted) = true then _ else _) =
      patchState (if (!granted) = true then _ else _) peer v
    by_cases fault : (!granted) = true
    · rw [if_pos fault, if_pos fault]
      rfl
    · rw [if_neg fault, if_neg fault]
      change ((s.setMem (((s.mem.write8 peer v).write64 (frameBase s) (s.readReg64 .x29)).write64
          (frameBase s + 8#64) (s.readReg64 .lr))).writeReg64 .sp (frameBase s)).advancePC =
        patchState (((s.setMem (frameMemory s)).writeReg64 .sp (frameBase s)).advancePC) peer v
      rw [comm0, comm1]
      have commute (m : Memory) (p : Address) :
          ((s.setMem (m.write8 peer v)).writeReg64 .sp p).advancePC =
            patchState (((s.setMem m).writeReg64 .sp p).advancePC) peer v := rfl
      exact commute (frameMemory s) (frameBase s)

private theorem store_local (base : Address) (s : State) (peer : Address) (v : BitVec 8)
    (away : ∀ i : Fin 8, peer ≠ s.readReg64 .x3 + BitVec.ofNat 64 i.val) :
    (program base).evalInst instructions[15]! (patchState s peer v) =
      patchState ((program base).evalInst instructions[15]! s) peer v := by
  have comm := write64_commute_patch s.mem (s.readReg64 .x3) peer 0 v away
  change (program base).evalInst (.str .X64 .xzr (.Offset .x3 0)) (patchState s peer v) =
    patchState ((program base).evalInst (.str .X64 .xzr (.Offset .x3 0)) s) peer v
  simp only [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, evalAddrMode, Memory.writeSized, MemWidth.bytes]
  have addr : (patchState s peer v).readReg64 .x3 = s.readReg64 .x3 := rfl
  have mem : (patchState s peer v).mem = s.mem.write8 peer v := rfl
  change (if !((patchState s peer v).mem.canWrite ((patchState s peer v).readReg64 .x3 + 0#64) 8)
      then _ else _) = _
  have az : s.readReg64 .x3 + 0 = s.readReg64 .x3 :=
    BitVec.add_zero _
  simp only [addr, mem, BitVec.add_zero, az, Bool.not_true, Bool.false_eq_true, if_false,
    Memory.canWrite, write8_allPerm]
  by_cases fault : (!s.mem.canWrite (s.readReg64 .x3) 8) = true
  · simp only [Memory.canWrite] at fault
    rw [if_pos fault, if_pos fault]
    rfl
  · simp only [Memory.canWrite] at fault
    rw [if_neg fault, if_neg fault]
    change (s.setMem ((s.mem.write8 peer v).write64 (s.readReg64 .x3) 0)).advancePC = _
    rw [comm]
    rfl

private theorem awayWord {peer p : Address} {xs : List DataAccess} {writes : Bool}
    (apart : ∀ access ∈ xs, disjoint peer access)
    (member : (⟨p, 8, writes⟩ : DataAccess) ∈ xs) :
    ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ peer :=
  fun i h => apart _ member i.val i.isLt h.symm

set_option maxRecDepth 4096 in
theorem local_instruction (base : Address) (s : State) (i : Site) (peer : Address) (v : BitVec 8)
    (apart : ∀ a ∈ accessAt s i, disjoint peer a) :
    (program base).evalInst instructions[i.val]! (patchState s peer v) =
      patchState ((program base).evalInst instructions[i.val]! s) peer v := by
  have choices : ∀ j : Site, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 := by decide +kernel
  have casesAt := choices i
  rcases casesAt with ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei|ei <;> subst i
  · have atFrame : frameBase s = s.sp - 16#64 := by rw [frameBase, BitVec.sub_eq_add_neg]; rfl
    have high : frameBase s + 8#64 = s.sp - 8#64 := by
      rw [frameBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    change ∀ a ∈ ([⟨s.sp - 16#64, 8, true⟩, ⟨s.sp - 8#64, 8, true⟩] : List DataAccess),
      disjoint peer a at apart
    exact spill_local base s peer v
      (by rw [atFrame]; exact fun j => (awayWord apart List.mem_cons_self j).symm)
      (by rw [high]; exact fun j => (awayWord apart (List.mem_cons_of_mem _ List.mem_cons_self) j).symm)
  · change (program base).evalInst instructions[1]! (patchState s peer v) =
      patchState ((program base).evalInst instructions[1]! s) peer v
    rw [set_frame, set_frame]
    rfl
  · change ∀ a ∈ ([⟨s.readReg64 .x0 + 32#64, 8, false⟩, ⟨s.readReg64 .x0 + 40#64, 8, false⟩] : List DataAccess),
      disjoint peer a at apart
    apply load_local
    · change ∀ j : Fin 8, s.readReg64 .x0 + 32#64 + BitVec.ofNat 64 j.val ≠ peer
      exact awayWord apart List.mem_cons_self
    · change ∀ j : Fin 8, s.readReg64 .x0 + 32#64 + 8#64 + BitVec.ofNat 64 j.val ≠ peer
      have hi : s.readReg64 .x0 + 32#64 + 8#64 = s.readReg64 .x0 + 40#64 := by
        rw [BitVec.add_assoc]
        rfl
      rw [hi]
      exact awayWord apart (List.mem_cons_of_mem _ List.mem_cons_self)
  · rfl
  · change (if ConditionHolds .EQ s.pstate then _ else _) =
      patchState (if ConditionHolds .EQ s.pstate then _ else _) peer v
    by_cases taken : ConditionHolds .EQ s.pstate = true
    · rw [if_pos taken, if_pos taken]
      rfl
    · rw [if_neg taken, if_neg taken]
      rfl
  · change ∀ a ∈ ([⟨s.readReg64 .x0, 8, false⟩, ⟨s.readReg64 .x0 + 8#64, 8, false⟩] : List DataAccess),
      disjoint peer a at apart
    apply load_local
    · change ∀ j : Fin 8, s.readReg64 .x0 + 0#64 + BitVec.ofNat 64 j.val ≠ peer
      rw [BitVec.add_zero]
      exact awayWord apart List.mem_cons_self
    · change ∀ j : Fin 8, s.readReg64 .x0 + 0#64 + 8#64 + BitVec.ofNat 64 j.val ≠ peer
      have hi : s.readReg64 .x0 + 0#64 + 8#64 = s.readReg64 .x0 + 8#64 := by
        rw [BitVec.add_zero]
      rw [hi]
      exact awayWord apart (List.mem_cons_of_mem _ List.mem_cons_self)
  · rfl
  · change (if ConditionHolds .CC s.pstate then _ else _) =
      patchState (if ConditionHolds .CC s.pstate then _ else _) peer v
    by_cases taken : ConditionHolds .CC s.pstate = true
    · rw [if_pos taken, if_pos taken]
      rfl
    · rw [if_neg taken, if_neg taken]
      rfl
  · rfl
  · change (if ConditionHolds .CC s.pstate then _ else _) =
      patchState (if ConditionHolds .CC s.pstate then _ else _) peer v
    by_cases taken : ConditionHolds .CC s.pstate = true
    · rw [if_pos taken, if_pos taken]
      rfl
    · rw [if_neg taken, if_neg taken]
      rfl
  · change ∀ a ∈ ([⟨s.readReg64 .x0 + 16#64, 8, false⟩, ⟨s.readReg64 .x0 + 24#64, 8, false⟩] : List DataAccess),
      disjoint peer a at apart
    apply load_local
    · change ∀ j : Fin 8, s.readReg64 .x0 + 16#64 + BitVec.ofNat 64 j.val ≠ peer
      exact awayWord apart List.mem_cons_self
    · change ∀ j : Fin 8, s.readReg64 .x0 + 16#64 + 8#64 + BitVec.ofNat 64 j.val ≠ peer
      have hi : s.readReg64 .x0 + 16#64 + 8#64 = s.readReg64 .x0 + 24#64 := by
        rw [BitVec.add_assoc]
        rfl
      rw [hi]
      exact awayWord apart (List.mem_cons_of_mem _ List.mem_cons_self)
  · rfl
  · change (if ConditionHolds .CC s.pstate then _ else _) =
      patchState (if ConditionHolds .CC s.pstate then _ else _) peer v
    by_cases taken : ConditionHolds .CC s.pstate = true
    · rw [if_pos taken, if_pos taken]
      rfl
    · rw [if_neg taken, if_neg taken]
      rfl
  · rfl
  · change (if ConditionHolds .CC s.pstate then _ else _) =
      patchState (if ConditionHolds .CC s.pstate then _ else _) peer v
    by_cases taken : ConditionHolds .CC s.pstate = true
    · rw [if_pos taken, if_pos taken]
      rfl
    · rw [if_neg taken, if_neg taken]
      rfl
  · exact store_local base s peer v (fun j => Ne.symm (awayWord apart List.mem_cons_self j))
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact restore_local base s peer v
      (awayWord apart List.mem_cons_self)
      (awayWord apart (List.mem_cons_of_mem _ List.mem_cons_self))
  · rfl

end Libp2p.ByteComparison.ARM64
