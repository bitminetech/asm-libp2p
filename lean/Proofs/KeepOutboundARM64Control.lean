import Proofs.KeepOutboundARM64Body
import Proofs.KeepOutboundARM64Bounds

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

theorem guardAt (h : Body c s q t) (site : Fin words.length)
    (pc : t.pc = atSite c.base site.val)
    {r : Reg} {nz : Bool} {off : Address} {target : Nat}
    (decode : instructions[site.val]! = .cbz .W64 nz r off)
    (offset : BitVec.ofNat 64 (4*site.val) + off = BitVec.ofNat 64 (4*target)) :
    ∃ u, Steps c [plain c site.val] t u ∧ Body c s q u ∧
      u.pc = atSite c.base (if (t.readReg64 r == 0) != nz then target else site.val+1) := by
  have run := stepAt h.data.frame.image h.running site pc decode trivial
  have effect : (program c.base).evalInst (.cbz .W64 nz r off) t =
      (if (t.readReg64 r == 0) != nz then t.setPC (t.pc + off) else t.advancePC) := by
    cases nz <;> simp [Program.evalInst, execInstWithSvc, State.readReg]
  rw [effect] at run
  split at run
  next yes =>
    exact ⟨_,run.steps,h.same h.running rfl rfl rfl,by
      rw [if_pos yes];change t.pc + off = _;rw [pc,atSite,BitVec.add_assoc,offset];rfl⟩
  next no =>
    exact ⟨_,run.steps,h.same h.running rfl rfl rfl,by
      rw [if_neg no];change t.pc + 4 = _;rw [pc];exact nextPC _ _⟩

theorem jump (h : Body c s q t) (site : Fin words.length)
    (pc : t.pc = atSite c.base site.val) {off : Address} {target : Nat}
    (decode : instructions[site.val]! = .b off)
    (offset : BitVec.ofNat 64 (4*site.val) + off = BitVec.ofNat 64 (4*target)) :
    ∃ u, Steps c [plain c site.val] t u ∧ Body c s q u ∧ u.pc = atSite c.base target := by
  have run := stepAt h.data.frame.image h.running site pc decode trivial
  refine ⟨_,run.steps,h.same h.running rfl rfl rfl,?_⟩
  change t.pc + off = _
  rw [pc,atSite,BitVec.add_assoc,offset];rfl

private theorem addition (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem inc (h : Body c s q t) (site : Fin words.length) (pc : t.pc = atSite c.base site.val)
    {r : Reg} (decode : instructions[site.val]! = .addSubImm .W64 .ADD r r 1 false) :
    Steps c [plain c site.val] t ((t.writeReg64 r (t.readReg64 r + 1)).advancePC) := by
  have step := stepAt h.data.frame.image h.running site pc decode trivial
  have effect : (program c.base).evalInst (.addSubImm .W64 .ADD r r 1 false) t =
      (t.writeReg64 r (t.readReg64 r + 1)).advancePC := by
    simp [Program.evalInst,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg,addition]
  rw [effect] at step
  exact step.steps

theorem countAdd (h : Body c s q t) (pc : t.pc = atSite c.base 24) :
    Steps c [plain c 24] t ((t.writeReg64 (.gpr 22)
      (t.readReg64 (.gpr 22) + t.readReg64 .x0)).advancePC) := by
  let instr := Instr.addSubShift .W64 .ADD (.gpr 22) (.gpr 22) .x0 .LSL 0
  have step := stepAt h.data.frame.image h.running ⟨24,by decide⟩ pc (inst:=instr) (by decide +kernel) trivial
  have effect : (program c.base).evalInst instr t =
      (t.writeReg64 (.gpr 22) (t.readReg64 (.gpr 22) + t.readReg64 .x0)).advancePC := by
    simp [instr,Program.evalInst,execInstWithSvc,execAddSubShift,evalAddSub,State.readReg,
      State.writeReg,addition,shiftVal,shift64]
  rw [effect] at step
  exact step.steps

end Libp2p.KeepOutbound.ARM64
