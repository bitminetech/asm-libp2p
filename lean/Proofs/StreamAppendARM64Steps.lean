import Requirements.StreamAppendARM64
import Proofs.ShellSizeARM64Steps

namespace Libp2p.StreamAppend.ARM64

open Arm64
open VarintLength.ARM64 (StepsN)

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def put (s : State) (r : Reg) (v : Word) : State := (s.writeReg64 r v).advancePC

def store (s : State) (a v : Word) : State := (s.setMem (s.mem.write64 a v)).advancePC

def effect (i : Fin 18) (s : State) : State :=
  match i.val with
  | 0 => put s x2 (s.mem.read64 (s.readReg64 x1 + 0))
  | 1 => put s x1 (s.mem.read64 (s.readReg64 x1 + 8))
  | 2 => put s x2 (s.readReg64 .x0 + s.readReg64 x2)
  | 3 => put s x5 (s.readReg64 .x0 + s.readReg64 x1)
  | 4 => put s x3 (s.mem.read64 (s.readReg64 x2 + 96))
  | 5 => put s x6 (s.mem.read64 (s.readReg64 x2 + 104))
  | 6 => put s x4 (s.mem.read64 (s.readReg64 x5 + 8))
  | 7 => (s.setPState (AddWithCarry64 (s.readReg64 x3) 1 false).2).advancePC
  | 8 => if !s.pstate.z then s.setPC (s.pc + 12) else s.advancePC
  | 9 => store s (s.readReg64 x2 + 88) (s.readReg64 x1)
  | 10 => s.setPC (s.pc + 12)
  | 11 => put s x3 (s.readReg64 .x0 + s.readReg64 x3)
  | 12 => store s (s.readReg64 x3 + 0) (s.readReg64 x1)
  | 13 => store s (s.readReg64 x2 + 96) (s.readReg64 x1)
  | 14 => put s x6 (s.readReg64 x6 + s.readReg64 x4)
  | 15 => store s (s.readReg64 x2 + 104) (s.readReg64 x6)
  | 16 => put s .x0 0
  | _ => s.setPC (s.readReg64 .lr)

theorem add_exact (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem cmn_zero (a : Word) : (AddWithCarry64 a 1 false).2.z = (a == noneOffset) := by
  change ((AddWithCarry64 a 1 false).1 == 0) = _
  rw [add_exact]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, noneOffset]
  exact ⟨fun h => by rw [← BitVec.add_sub_cancel a 1, h]; rfl,
    fun h => by rw [h]; rfl⟩

theorem loadEffect (base : Word) (s : State) (dst : Reg) (src : BitVec 5) (off : Word)
    (grant : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset (.gpr src) off)) s =
      put s dst (s.mem.read64 (s.readReg64 (.gpr src) + off)) := by
  simp [program, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.readSized, State.writeReg, put]

theorem storeEffect (base : Word) (s : State) (source : Reg) (src : BitVec 5) (off : Word)
    (grant : s.mem.canWrite (s.readReg64 (.gpr src) + off) 8 = true) :
    (program base).evalInst (.str .X64 source (.Offset (.gpr src) off)) s =
      store s (s.readReg64 (.gpr src) + off) (s.readReg64 source) := by
  simp [program, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant, Memory.writeSized, store]

theorem loadGrant (s : State) (dst : Reg) (src : BitVec 5) (off : Word)
    (right : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    granted s (.ldr .W64 .X64 false dst (.Offset (.gpr src) off)) := by
  constructor
  · intro a n w seen
    simp [observed, WantsPartial.ARM64.observed, evalAddrMode] at seen
    obtain ⟨rfl, rfl, rfl⟩ := seen
    exact right
  · intro impossible
    cases impossible

theorem storeGrant (s : State) (dst : Reg) (src : BitVec 5) (off : Word)
    (right : s.mem.canWrite (s.readReg64 (.gpr src) + off) 8 = true) :
    granted s (.str .X64 dst (.Offset (.gpr src) off)) := by
  constructor
  · intro a n w seen
    simp [observed, WantsPartial.ARM64.observed, evalAddrMode] at seen
    obtain ⟨rfl, rfl, rfl⟩ := seen
    exact right
  · intro impossible
    cases impossible

theorem instruction_effect (base : Word) (n : Fin 18) (s : State)
    (grant : granted s instructions[n.val]!) :
    (program base).evalInst instructions[n.val]! s = effect n s := by
  have selected : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
    n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 := by omega
  rcases selected with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
  | rfl
  | exact loadEffect base s _ _ _ (grant.1 _ 8 false List.mem_cons_self)
  | exact storeEffect base s _ _ _ (grant.1 _ 8 true List.mem_cons_self)
  | exact (storeEffect base s _ _ 0 (grant.1 _ 8 true (List.mem_cons_self))).trans (by
        simp only [effect, BitVec.add_zero, x1, x3])
  | exact (loadEffect base s _ _ 0 (grant.1 _ 8 false (List.mem_cons_self))).trans (by
        simp only [effect, BitVec.add_zero, x1, x3])
  | change put s _ (AddWithCarry64 _ (_ <<< (0 : Nat)) false).1 = _
    simp only [Nat.shiftLeft_zero]
    have roundtrip (w : Word) : (↑w.toNat : Word) = w := by
      exact BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt w.isLt)
    rw [roundtrip, add_exact]
    rfl

theorem atInstruction {base : Word} {i : Input} {s t : State} (n : Fin 18)
    (live : s.status = .Running) (pc : s.pc = site base n)
    (image : HasImage base s.mem) (grant : granted s instructions[n.val]!)
    (same : observed s instructions[n.val]! = eventAt base i n)
    (effectEq : effect n s = t) :
    Retired base s t (eventAt base i n) := by
  have imageEq : (words.length : Nat) = 18 := rfl
  have fetch := fetch_instruction image (Fin.cast imageEq.symm n)
  have f : (program base).fetchMem s.mem s.pc = some instructions[n.val]! := by
    rw [pc, getElem!_pos instructions n.val (show n.val < instructions.length from n.isLt)]
    exact fetch
  have run := Retired.step n live pc f grant
  rw [instruction_effect base n s grant, effectEq, same] at run
  exact run

theorem Retired.toStep {base : Word} {s t : State} {o : Access}
    (run : Retired base s t o) : Step (program base) s t := by
  cases run with
  | step n live _ fetch _ => exact Step.exec live fetch

theorem Retires.toSteps {base : Word} {s t : State} {o : List Access}
    (run : Retires base o s t) : StepsN (program base) o.length s t := by
  induction run with
  | done => exact .refl _
  | next first _ ih => exact .step first.toStep ih

end Libp2p.StreamAppend.ARM64
