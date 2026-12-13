import Proofs.EventRoomARM64Support

namespace Libp2p.EventRoom.ARM64

open Arm64
open VarintLength.ARM64 (compareFlags compare_carry ambient)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 7000000

private abbrev r : BitVec 5 → Reg := .gpr

def sitePC (base : Addr) (n : Nat) : Addr := base + BitVec.ofNat 64 (4 * n)
def evt (base : Addr) (s : State) (n : Nat) : Access :=
  traceAt base (stateAddress s) (eventAddress s) (quicAddress s) (outputAddress s) n

structure Snapshot (original now : State) : Prop where
  state : now.readReg64 .x0 = stateAddress original
  event : now.readReg64 .x1 = eventAddress original
  output : now.readReg64 x2 = outputAddress original
  mem : now.mem = original.mem
  running : now.status = original.status

theorem Snapshot.initial (s : State) : Snapshot s s :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Snapshot.setPC {s t : State} (h : Snapshot s t) (p : Addr) : Snapshot s (t.setPC p) := ⟨h.state, h.event, h.output, h.mem, h.running⟩

theorem Snapshot.flags {s t : State} (h : Snapshot s t) (flags : PState) :
    Snapshot s (t.setPState flags) := ⟨h.state, h.event, h.output, h.mem, h.running⟩

theorem Snapshot.write {s t : State} (h : Snapshot s t) (i : BitVec 5) (v : Addr)
    (h0 : i ≠ 0#5) (h1 : i ≠ 1#5) (h2 : i ≠ 2#5) :
    Snapshot s (t.writeReg64 (.gpr i) v) := by
  by_cases zero : i = 31#5
  · subst i
    exact ⟨h.state, h.event, h.output, h.mem, h.running⟩
  constructor
  · simpa [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, zero, h0, Ne.symm h0]
        using h.state
  · simpa [State.readReg64, State.writeReg64, RegFile.read, RegFile.write, zero, h1, Ne.symm h1]
        using h.event
  · simpa [x2, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, zero, h2, Ne.symm h2]
        using h.output
  · exact h.mem
  · exact h.running

theorem pc_add (base : Addr) (i j : Nat) :
    sitePC base i + BitVec.ofNat 64 (4 * j) = sitePC base (i + j) := by
  simp [sitePC, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem pc_next (base : Addr) (i : Nat) : sitePC base i + 4#64 = sitePC base (i + 1) :=
  pc_add base i 1

theorem Retires.append {p : Program} {s t u : State} {xs ys : List Access}
    (x : Retires p xs s t) (y : Retires p ys t u) : Retires p (xs ++ ys) s u := by
  induction x with
  | done => exact y
  | next first _ ih => exact .next first (ih y)

theorem retire {base : Addr} {s t u : State} (entry : Entry base s)
    (snap : Snapshot s t) (i : Fin 37) {op : Instr}
    (shape : instructions[i.val] = op) (pc : t.pc = sitePC base i.val)
    (grant : accessGranted t op) (observation : observe t op = evt base s i.val)
    (effect : (program base).evalInst op t = u) :
    Retires (program base) [evt base s i.val] t u := by
  apply atSite i (snap.mem ▸ entry.loaded) (snap.running.trans entry.running) pc
    (shape.symm ▸ grant) (shape.symm ▸ observation) (shape.symm ▸ effect) (.done u)

theorem retiring_load {base : Addr} {s t : State} (entry : Entry base s)
    (snap : Snapshot s t) (i : Fin 37) (dst src : Reg) (off addr : Addr)
    (shape : instructions[i.val] = .ldr .W64 .X64 false dst (.Offset src off))
    (pc : t.pc = sitePC base i.val) (outsideStack : src ≠ .sp)
    (effective : t.readReg64 src + off = addr)
    (grant : t.mem.canRead addr 8 = true) (data : (evt base s i.val).2 = some (addr, 8)) :
    Retires (program base) [evt base s i.val] t
      ((t.writeReg64 dst (s.mem.read64 addr)).setPC (sitePC base (i.val+1))) := by
  refine retire entry snap i shape pc ?_ ?_ ?_
  · change t.mem.canRead (t.readReg64 src + off) 8 = true
    rwa [effective]
  · change (t.pc, some (t.readReg64 src + off, 8)) = _
    rw [pc, effective]
    exact Prod.ext rfl data.symm
  · have allowed : t.mem.canRead (t.readReg64 src + off) 8 = true := by rwa [effective]
    have spCheck : checkAddrSPAligned t (.Offset src off) = true := by
      cases src <;> simp_all [checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg]
    have allowedOriginal : s.mem.canRead addr 8 = true := snap.mem ▸ grant
    simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, spCheck, allowed,
      Memory.readSized, State.writeReg, effective, snap.mem, allowedOriginal]
    change (t.writeReg64 dst (s.mem.read64 addr)).setPC (t.pc + 4#64) = _
    rw [pc, pc_add base i.val 1]

theorem pure {base : Addr} {s t u : State} (entry : Entry base s) (snap : Snapshot s t)
    (i : Fin 37) {op : Instr} (shape : instructions[i.val] = op)
    (pc : t.pc = sitePC base i.val)
    (grant : accessGranted t op)
    (silentOp : (observe t op).2 = none) (expected : (evt base s i.val).2 = none)
    (effect : (program base).evalInst op t = u) :
    Retires (program base) [evt base s i.val] t u :=
  retire entry snap i shape pc grant (Prod.ext pc (silentOp.trans expected.symm)) effect

theorem compare_tag {base : Addr} {s t : State} (entry : Entry base s) (snap : Snapshot s t)
    (i : Fin 37) (tag : BitVec 12)
    (shape : instructions[i.val] = .addSubImm .W64 .SUBS .xzr (.gpr 3#5) tag false)
    (pc : t.pc = sitePC base i.val) (known : t.readReg64 (.gpr 3#5) = kind s)
    (silent : (evt base s i.val).2 = none) :
    Retires (program base) [evt base s i.val] t
      ((t.setPState (compareFlags (kind s) (tag.zeroExtend 64))).setPC (sitePC base (i.val+1))) := by
  apply pure entry snap i shape pc trivial rfl silent
  change (t.setPState (compareFlags (t.readReg64 (.gpr 3#5)) (tag.zeroExtend 64))).setPC (t.pc + 4#64) = _
  rw [known, pc, pc_add base i.val 1]

theorem branch_tag {base : Addr} {s t : State} (entry : Entry base s) (snap : Snapshot s t)
    (i : Fin 37) (tag : Addr) (eqBranch : Bool) (dist : Nat)
    (shape : instructions[i.val] = .bCond (if eqBranch then .EQ else .NE) (BitVec.ofNat 64 (4*dist)))
    (pc : t.pc = sitePC base i.val) (flags : t.pstate = compareFlags (kind s) tag)
    (silent : (evt base s i.val).2 = none) :
    Retires (program base) [evt base s i.val] t
      (t.setPC (sitePC base (if (kind s == tag) == eqBranch then i.val+dist else i.val+1))) := by
  cases eqBranch
  · apply pure entry snap i shape pc trivial rfl silent
    change (if !t.pstate.z then t.setPC (t.pc + BitVec.ofNat 64 (4*dist)) else t.advancePC) = _
    rw [flags, ShellSize.ARM64.compare_zero]
    cases h : (kind s == tag) <;> simp [h, pc, pc_add, pc_next, State.advancePC, State.setPC]
  · apply pure entry snap i shape pc trivial rfl silent
    change (if t.pstate.z then t.setPC (t.pc + BitVec.ofNat 64 (4*dist)) else t.advancePC) = _
    rw [flags, ShellSize.ARM64.compare_zero]
    cases h : (kind s == tag) <;> simp [h, pc, pc_add, pc_next, State.advancePC, State.setPC]

end Libp2p.EventRoom.ARM64
