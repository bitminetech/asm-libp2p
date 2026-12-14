import Models.QEvDropARM64
import Proofs.VarintLengthARM64

namespace Libp2p.QEvDrop.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry)

def cursorAddress (s : State) : Addr := s.readReg64 .x5 + s.readReg64 .x3

def changeReg (s : State) (r : Reg) (value : Addr) : State :=
  (s.writeReg64 r value).advancePC

def scanEffect (i : Nat) (s : State) : State :=
  match i with
  | 6 => if s.readReg64 .x1 = 0 then s.setPC (s.pc + 28) else s.advancePC
  | 7 => (s.setPState (compareFlags (s.readReg64 .x3) (s.readReg64 .x4))).advancePC
  | 8 => if s.pstate.c then s.setPC (s.pc + 20) else s.advancePC
  | 9 => changeReg s .x6 (s.mem.read64 (cursorAddress s))
  | 10 => changeReg s .x3 (s.readReg64 .x3 + s.readReg64 .x6)
  | 11 => changeReg s .x1 (s.readReg64 .x1 - 1)
  | 12 => s.setPC (s.pc - 24)
  | _ => s

def scanAccess (i : Nat) (s : State) : Addr × List (Addr × Nat × Bool) :=
  (s.pc, if i = 9 then [(cursorAddress s, 8, false)] else [])

def scanPermit (i : Nat) (s : State) : Prop :=
  i = 9 → s.mem.canRead (cursorAddress s) 8 = true

private theorem scanEffect_correct {base : Addr} {i : Nat} (s : State)
    (siteRange : 6 ≤ i ∧ i ≤ 12) (grant : scanPermit i s) :
    (program base).evalInst instructions[i]! s = scanEffect i s := by
  have possibilities : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases possibilities with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (if (s.readReg64 .x1 == 0) then _ else _) = _
    simp [scanEffect]
  · change (s.setPState (compareFlags (s.readReg64 .x3)
        (s.readReg64 .x4 <<< 0))).advancePC = _
    simp [scanEffect]
  · rfl
  · have read := grant rfl
    change s.mem.canRead (s.readReg64 .x5 + s.readReg64 .x3) 8 = true at read
    change (program base).evalInst (.ldr .W64 .X64 false .x6
      (.RegOffset .x5 .x3 .UXTX 0)) s = _
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, AddrMode.baseReg,
      checkRegSPAligned, evalAddrMode, extendVal, read, cursorAddress, Memory.readSized,
      State.writeReg, scanEffect, changeReg]
  · change (s.writeReg64 .x3
        (AddWithCarry64 (s.readReg64 .x3) (s.readReg64 .x6 <<< (0 : Nat)) false).1).advancePC = _
    simp [scanEffect, changeReg, AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  · change (s.writeReg64 .x1 (AddWithCarry64 (s.readReg64 .x1) (~~~(1#64)) true).1).advancePC = _
    simp [scanEffect, changeReg, AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add, BitVec.add_comm]
    rw [← BitVec.add_assoc]
    rfl
  · simp [scanEffect, BitVec.sub_eq_add_neg]
    rfl

inductive ScanStep (base : Addr) :
    State → State → (Addr × List (Addr × Nat × Bool)) → Prop
  | fetched (i : Fin 31) (range : 6 ≤ i.val ∧ i.val ≤ 12)
      (position : s.pc = site base i.val) (running : s.status = .Running)
      (instruction : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (grant : scanPermit i.val s) :
      ScanStep base s ((program base).evalInst instructions[i.val]! s) (scanAccess i.val s)

theorem checked_scan_site {base : Addr} {s : State} (i : Fin 31)
    (range : 6 ≤ i.val ∧ i.val ≤ 12) (image : HasImage base s.mem)
    (position : s.pc = site base i.val) (running : s.status = .Running) (grant : scanPermit i.val s) :
    ScanStep base s (scanEffect i.val s) (scanAccess i.val s) := by
  rw [← scanEffect_correct s range grant]
  exact .fetched i range position running (by rw [position]; exact fetch image i) grant

inductive ScanRun (base : Addr) : State → List (Addr × List (Addr × Nat × Bool)) → State → Prop
  | done : ScanRun base s [] s
  | next : ScanStep base s t access → ScanRun base t rest u → ScanRun base s (access :: rest) u

def roll (s : State) : List Nat → State
  | [] => s
  | i :: rest => roll (scanEffect i s) rest

def traceFrom (s : State) : List Nat → List (Addr × List (Addr × Nat × Bool))
  | [] => []
  | i :: rest => scanAccess i s :: traceFrom (scanEffect i s) rest

def Located (base : Addr) (s : State) : List Nat → Prop
  | [] => True
  | i :: rest =>
    (6 ≤ i ∧ i ≤ 12) ∧ s.pc = site base i ∧ s.status = .Running ∧ HasImage base s.mem ∧
      scanPermit i s ∧ Located base (scanEffect i s) rest

theorem run_located {base : Addr} {s : State} {path : List Nat} (located : Located base s path) :
    ScanRun base s (traceFrom s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done
  | cons i path ih =>
    obtain ⟨range, position, running, image, grant, tail⟩ := located
    exact .next (checked_scan_site ⟨i, by omega⟩ range image position running grant) (ih tail)

theorem roll_append (s : State) (front back : List Nat) :
    roll s (front ++ back) = roll (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i front ih => exact ih _

theorem Located.append {base : Addr} {s : State} {front back : List Nat}
    (left : Located base s front) (right : Located base (roll s front) back) :
    Located base s (front ++ back) := by
  induction front generalizing s with
  | nil => exact right
  | cons i front ih =>
    obtain ⟨bound, pc, live, image, permit, next⟩ := left
    exact ⟨bound, pc, live, image, permit, ih next right⟩

end Libp2p.QEvDrop.ARM64
