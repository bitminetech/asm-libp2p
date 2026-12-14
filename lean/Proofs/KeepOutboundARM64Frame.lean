import Requirements.KeepOutboundARM64Entry
import Requirements.KeepOutboundARM64

namespace Libp2p.KeepOutbound.ARM64

open Arm64

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

abbrev Datum := Option ListOutbound.ARM64.DataAccess

def Step (base : Address) (n : Nat) (s t : State) (data : Datum := none) : Prop :=
  Retires base [(atSite base n,data)] s t

inductive Run (base : Address) : List Access → State → State → Prop where
  | done (s : State) : Run base [] s s
  | next {n ns s t u d} : Step base n s t d → Run base ns t u →
      Run base ((atSite base n,d) :: ns) s u

def restoreEvents (base sp : Address) : List Access :=
  [(atSite base 59,some ⟨sp + 80,16,false⟩),
   (atSite base 60,some ⟨sp + 64,16,false⟩),
   (atSite base 61,some ⟨sp + 48,16,false⟩),
   (atSite base 62,some ⟨sp + 32,16,false⟩),
   (atSite base 63,some ⟨sp + 16,16,false⟩),
   (atSite base 64,some ⟨sp,16,false⟩),(atSite base 65,none)]

theorem stepAt {base : Address} {s : State} (image : HasImage base s.mem)
    (live : s.status = .Running) (i : Fin words.length) (pc : s.pc = atSite base i.val)
    {inst : Instr} (decoded : instructions[i.val]! = inst) (allowed : granted s inst) :
    Step base i.val s ((program base).evalInst inst s) (observe s inst).2 := by
  have fetch := fetch_instruction image i
  have indexed : instructions[i.val] = inst :=
    (getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)).symm.trans decoded
  have fetched : (program base).fetchMem s.mem s.pc = some inst := by
    rw [pc]
    exact fetch.trans (congrArg some indexed)
  have address : (observe s inst).1 = s.pc := by cases inst <;> rfl
  unfold Step
  rw [← address.trans pc]
  exact .step live fetched (.inl ⟨i,pc,decoded⟩) allowed (.done _)

theorem nextPC (base : Address) (site : Nat) :
    atSite base site + 4 = atSite base (site + 1) := by
  simp only [atSite, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem saveLink {base : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 0)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (stackBase s) 8 = true)
    (w1 : s.mem.canWrite (stackBase s + 8#64) 8 = true) :
    Step base 0 s (((s.setMem ((s.mem.write64 (stackBase s) (s.readReg64 .x29)).write64
      (stackBase s + 8#64) (s.readReg64 .lr))).writeReg64 .sp (stackBase s)).advancePC)
      (some ⟨stackBase s,16,true⟩) := by
  let instr := Instr.stp .W64 .x29 .lr (.PreIndex .sp (-112#64))
  have decoded : instructions[0]! = instr := by decide +kernel
  have bits : stackBase s = s.sp + 18446744073709551504#64 := by
    unfold stackBase
    rw [BitVec.sub_eq_add_neg]
    rfl
  have allowed : granted s instr := by
    change s.mem.canWrite (s.sp + (-112#64)) 8 = true ∧
      s.mem.canWrite (s.sp + (-112#64) + 8) 8 = true
    have displacement : (-112#64) = 18446744073709551504#64 := rfl
    rw [displacement, ← bits]
    exact ⟨w0, w1⟩
  have step := stepAt image live ⟨0, by decide⟩ pc decoded allowed
  rw [bits] at w0 w1 ⊢
  have effect : (program base).evalInst instr s =
      (((s.setMem ((s.mem.write64 (s.sp + 18446744073709551504#64) (s.readReg64 .x29)).write64
        (s.sp + 18446744073709551504#64 + 8#64) (s.readReg64 .lr))).writeReg64
        .sp (s.sp + 18446744073709551504#64)).advancePC) := by
    simp [instr, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
      State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]
  exact effect ▸ step

theorem restoreLink {base : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 64)
    (aligned : s.spAligned = true)
    (r0 : s.mem.canRead s.sp 8 = true) (r1 : s.mem.canRead (s.sp + 8#64) 8 = true) :
    Step base 64 s ((((s.writeReg64 .sp (s.sp + 112#64)).writeReg64 .x29
      (s.mem.read64 s.sp)).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC)
      (some ⟨s.sp,16,false⟩) := by
  let instr := Instr.ldp .W64 false .x29 .lr (.PostIndex .sp 112#64)
  have decoded : instructions[64]! = instr := by decide +kernel
  have allowed : granted s instr := ⟨r0, r1⟩
  have step := stepAt image live ⟨64, by decide⟩ pc decoded allowed
  have effect : (program base).evalInst instr s =
      ((((s.writeReg64 .sp (s.sp + 112#64)).writeReg64 .x29
        (s.mem.read64 s.sp)).writeReg64 .lr (s.mem.read64 (s.sp + 8#64))).advancePC) := by
    simp [instr, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode, State.readReg64,
      checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized, State.writeReg]
  exact effect ▸ step

theorem returnLink {base : Address} {s : State}
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base 65) :
    Step base 65 s (s.setPC (s.readReg64 .lr)) := by
  have step := stepAt image live ⟨65, by decide⟩ pc (inst := .ret .lr) (by decide +kernel) trivial
  exact step

theorem savePair {base : Address} {s : State} (i : Fin words.length)
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base i.val)
    (regA regB : Reg) (disp : Address)
    (decode : instructions[i.val]! = (.stp .W64 regA regB (.Offset .sp disp)))
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + disp) 8 = true)
    (w1 : s.mem.canWrite (s.sp + disp + 8#64) 8 = true) :
    Step base i.val s ((s.setMem ((s.mem.write64 (s.sp + disp) (s.readReg64 regA)).write64
      (s.sp + disp + 8#64) (s.readReg64 regB))).advancePC)
      (some ⟨s.sp + disp,16,true⟩) := by
  have allowed : granted s (.stp .W64 regA regB (.Offset .sp disp)) := ⟨w0, w1⟩
  have step := stepAt image live i pc decode allowed
  have effect : (program base).evalInst (.stp .W64 regA regB (.Offset .sp disp)) s =
      ((s.setMem ((s.mem.write64 (s.sp + disp) (s.readReg64 regA)).write64
        (s.sp + disp + 8#64) (s.readReg64 regB))).advancePC) := by
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
      State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]
  exact effect ▸ step

theorem restorePair {base : Address} {s : State} (i : Fin words.length)
    (image : HasImage base s.mem) (live : s.status = .Running) (pc : s.pc = atSite base i.val)
    (regA regB : Reg) (disp : Address)
    (decode : instructions[i.val]! = (.ldp .W64 false regA regB (.Offset .sp disp)))
    (aligned : s.spAligned = true)
    (r0 : s.mem.canRead (s.sp + disp) 8 = true)
    (r1 : s.mem.canRead (s.sp + disp + 8#64) 8 = true) :
    Step base i.val s (((s.writeReg64 regA (s.mem.read64 (s.sp + disp))).writeReg64
      regB (s.mem.read64 (s.sp + disp + 8#64))).advancePC)
      (some ⟨s.sp + disp,16,false⟩) := by
  have allowed : granted s (.ldp .W64 false regA regB (.Offset .sp disp)) := ⟨r0, r1⟩
  have step := stepAt image live i pc decode allowed
  have effect : (program base).evalInst (.ldp .W64 false regA regB (.Offset .sp disp)) s =
      (((s.writeReg64 regA (s.mem.read64 (s.sp + disp))).writeReg64
        regB (s.mem.read64 (s.sp + disp + 8#64))).advancePC) := by
    simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
      State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, r0, r1, Memory.readSized,
      State.writeReg]
  exact effect ▸ step

end Libp2p.KeepOutbound.ARM64
