import Requirements.GsProposalARM64
import Proofs.MplexHeaderARM64
import Proofs.VarintLengthARM64

namespace Libp2p.GsProposal.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (StepsN compareFlags compare_carry write8_allPerm)

set_option linter.unusedSimpArgs false

def pcAt (base : Addr) (site : Nat) : Addr := base + BitVec.ofNat 64 (4 * site)

theorem pc_next (base : Addr) (i : Nat) : pcAt base i + 4#64 = pcAt base (i + 1) := by
  simp only [pcAt, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem load64 (base : Addr) (s : State) (destination source : BitVec 5) (offset : Addr)
    (grant : s.mem.canRead (s.readReg64 (.gpr source) + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr destination) (.Offset (.gpr source) offset)) s =
      (s.writeReg64 (.gpr destination) (s.mem.read64 (s.readReg64 (.gpr source) + offset))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLdr, State.writeReg, checkAddrSPAligned,
    evalAddrMode, checkRegSPAligned, AddrMode.baseReg, grant, Memory.readSized]

theorem store64 (base : Addr) (s : State) (source target : BitVec 5) (offset : Addr)
    (grant : s.mem.canWrite (s.readReg64 (.gpr target) + offset) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr source) (.Offset (.gpr target) offset)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr target) + offset) (s.readReg64 (.gpr source)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, State.readReg, checkAddrSPAligned,
    evalAddrMode, checkRegSPAligned, AddrMode.baseReg, grant, Memory.writeSized]

theorem addShift (base : Addr) (s : State) (dst a b : BitVec 5) (shift : Nat) (bounded : shift < 64) :
    (program base).evalInst (.addSubShift .W64 .ADD (.gpr dst) (.gpr a) (.gpr b) .LSL shift) s =
      (s.writeReg64 (.gpr dst) (s.readReg64 (.gpr a) + (s.readReg64 (.gpr b) <<< shift))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, AddWithCarry64,
    State.readReg, State.writeReg, shiftVal, shift64]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.add_comm, Nat.mod_eq_of_lt bounded]

theorem subs (base : Addr) (s : State) (dst a b : BitVec 5) :
    (program base).evalInst (.addSubShift .W64 .SUBS (.gpr dst) (.gpr a) (.gpr b) .LSL 0) s =
      ((s.writeReg64 (.gpr dst) (s.readReg64 (.gpr a) - s.readReg64 (.gpr b))).setPState
        (compareFlags (s.readReg64 (.gpr a)) (s.readReg64 (.gpr b)))).advancePC := by
  have sub_value (x y : BitVec 64) : (evalAddSub .W64 .SUBS x y none).1 = x - y := by
    change (1#65 + ((~~~y).setWidth 65 + x.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
    rw [BitVec.setWidth_not (by decide), BitVec.setWidth_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  simp only [Program.evalInst, execInstWithSvc, execAddSubShift, State.readReg,
    State.writeReg, shiftVal, shift64, Nat.zero_mod, BitVec.shiftLeft_zero, sub_value]
  rfl

theorem selectSaturated (base : Addr) (s : State) :
    (program base).evalInst (.condSelect .W64 .CSEL x9 x9 .xzr .CS) s =
      (s.writeReg64 x9 (if s.pstate.c then s.readReg64 x9 else 0)).advancePC := by
  rfl

theorem literal_address (base : Addr) (v : Version) :
    (base + 56#64) + (BitVec.ofNat 64 (row v) <<< (4 : Nat)) = literal base v := by
  unfold literal literalOffset
  congr 1
  cases v <;> decide +kernel

theorem observedStep {base : Addr} {s t : State} {event : Access} (i : Fin 14)
    (loaded : HasImage base s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt base i.val) (grant : accessGranted s instructions[i.val]!)
    (transition : (program base).evalInst instructions[i.val]! s = t)
    (observed : observe s instructions[i.val]! = event) :
    ObservedStep (program base) s t event := by
  subst t event
  have bound : i.val < instructions.length := i.isLt
  refine .exec live ?_ ?_ grant
  · rw [pc]
    simpa only [getElem!_pos, bound] using fetch_instruction loaded i
  · rw [getElem!_pos instructions i.val bound]
    exact List.getElem_mem _

theorem Retires.steps {p : Program} {trace : List Access} {s t : State}
    (run : Retires p trace s t) : StepsN p trace.length s t := by
  induction run with
  | done => exact .refl _
  | next step _ rest =>
    cases step with
    | exec live fetched _ _ => exact .step (.exec live fetched) rest

theorem write_canWrite (m : Memory) (a v b : Addr) (n : Nat) :
    (m.write64 a v).canWrite b n = m.canWrite b n := by
  simp only [Memory.write64, Memory.canWrite, write8_allPerm]

theorem updateImage {base address : Addr} {m : Memory} (v : Addr)
    (loaded : HasImage base m) (outside : Disjoint base 104 address 8) :
    HasImage base (m.write64 address v) := by
  intro i
  obtain ⟨aligned, exec, word⟩ := loaded i
  have same : Agree (m.write64 address v) m base 104 := Agree.write64 (fun _ _ => rfl) outside
  have atSite := same.subspan (offset := 4 * i.val) (size := 4) (by
    have hi : i.val < 14 := i.isLt
    omega)
  exact ⟨aligned, atSite.canExec.trans exec, atSite.read32.trans word⟩

end Libp2p.GsProposal.ARM64
