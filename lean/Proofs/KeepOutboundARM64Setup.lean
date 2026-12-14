import Proofs.KeepOutboundARM64Call
import Proofs.KeepOutboundARM64Init
import Proofs.KeepOutboundARM64Memory

namespace Libp2p.KeepOutbound.ARM64

open Arm64

def setupSite (call : Fin 3) : Nat := (lookupSite call).val - 5
def lookupIndex (call : Fin 3) : Reg := if call = 2 then .gpr 24 else .gpr 23

def setupIndex (s : State) : Address := s.sp + 96#64
def setupResult (s : State) : Address := s.sp + 104#64

private theorem setup_instructions (call : Fin 3) :
    instructions[setupSite call]! = .str .X64 (lookupIndex call) (.Offset .sp 96#64) ∧
    instructions[setupSite call + 1]! = move .x0 (.gpr 19) ∧
    instructions[setupSite call + 2]! = .addSubImm .W64 .ADD .x1 .sp 96 false ∧
    instructions[setupSite call + 3]! = move (.gpr 2) (.gpr 26) ∧
    instructions[setupSite call + 4]! = .addSubImm .W64 .ADD (.gpr 3) .sp 104 false := by
  revert call
  decide +kernel

private theorem setup_bound (call : Fin 3) : setupSite call + 4 < words.length := by
  revert call
  decide +kernel

private theorem setup_call (call : Fin 3) : setupSite call + 5 = (lookupSite call).val := by
  revert call
  decide +kernel

structure High (s t : State) : Prop where
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  x19 : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  x20 : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  x21 : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  x22 : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  x23 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  x25 : t.readReg64 (.gpr 25) = s.readReg64 (.gpr 25)
  x26 : t.readReg64 (.gpr 26) = s.readReg64 (.gpr 26)

def setupEvents (base stack : Address) (call : Fin 3) : List Access :=
  let n := setupSite call
  [(atSite base n,some ⟨stack + 96,8,true⟩),(atSite base (n+1),none),
    (atSite base (n+2),none),(atSite base (n+3),none),(atSite base (n+4),none)]

theorem lookup_setup {base : Address} {s : State} (call : Fin 3)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = atSite base (setupSite call)) (aligned : s.spAligned = true)
    (writable : s.mem.canWrite (setupIndex s) 8 = true)
    (apart : ∀ j : Fin 8, ¬ CodeByte base (setupIndex s + BitVec.ofNat 64 j.val)) :
    ∃ t, Run base (setupEvents base s.sp call) s t ∧
      t.pc = atSite base (lookupSite call).val ∧ t.status = .Running ∧
      t.mem = s.mem.write64 (setupIndex s) (s.readReg64 (lookupIndex call)) ∧
      t.sp = s.sp ∧ t.readReg64 .x0 = s.readReg64 (.gpr 19) ∧
      t.readReg64 .x1 = setupIndex s ∧ t.readReg64 (.gpr 2) = s.readReg64 (.gpr 26) ∧
      t.readReg64 (.gpr 3) = setupResult s ∧ High s t := by
  let n := setupSite call
  have bound := setup_bound call
  obtain ⟨d0, d1, d2, d3, d4⟩ := setup_instructions call
  let a0 := (s.setMem (s.mem.write64 (setupIndex s) (s.readReg64 (lookupIndex call)))).advancePC
  have h0 : Step base n s a0 (some ⟨setupIndex s,8,true⟩) := by
    let instr := Instr.str .X64 (lookupIndex call) (.Offset .sp 96#64)
    have grant : granted s instr := writable
    have step := stepAt image running ⟨n, by dsimp [n]; omega⟩ pc d0 grant
    have effect : (program base).evalInst instr s = a0 := by
      simp [instr, a0, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, State.readReg64, aligned, setupIndex, Memory.writeSized,
        show s.mem.canWrite (s.sp + 96#64) 8 = true from writable]
    exact effect ▸ step
  have newImage : HasImage base a0.mem := write64_code _ image apart
  have p0 : a0.pc = atSite base (n + 1) := by
    change s.pc + 4#64 = _
    rw [pc]
    exact nextPC base n
  let a1 := (a0.writeReg64 .x0 (a0.readReg64 (.gpr 19))).advancePC
  have h1 : Step base (n + 1) a0 a1 := by
    have step := stepAt (s := a0) newImage running ⟨n + 1, by dsimp [n]; omega⟩ p0 d1 trivial
    rw [move_effect] at step
    exact step
  have p1 : a1.pc = atSite base (n + 2) := by
    change a0.pc + 4#64 = _
    rw [p0]
    exact nextPC base (n + 1)
  let a2 := (a1.writeReg64 .x1 (setupIndex s)).advancePC
  have h2 : Step base (n + 2) a1 a2 := by
    have step := stepAt (s := a1) newImage running ⟨n + 2, by dsimp [n]; omega⟩ p1 d2 trivial
    have effect : (program base).evalInst (.addSubImm .W64 .ADD .x1 .sp 96 false) a1 = a2 := by
      simp [Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
        evalAddSub, AddWithCarry64, BitVec.setWidth_add]
      rw [BitVec.add_comm]
      rfl
    exact effect ▸ step
  have p2 : a2.pc = atSite base (n + 3) := by
    change a1.pc + 4#64 = _
    rw [p1]
    exact nextPC base (n + 2)
  let a3 := (a2.writeReg64 (.gpr 2) (a2.readReg64 (.gpr 26))).advancePC
  have h3 : Step base (n + 3) a2 a3 := by
    have step := stepAt (s := a2) newImage running ⟨n + 3, by dsimp [n]; omega⟩ p2 d3 trivial
    rw [move_effect] at step
    exact step
  have p3 : a3.pc = atSite base (n + 4) := by
    change a2.pc + 4#64 = _
    rw [p2]
    exact nextPC base (n + 3)
  let a4 := (a3.writeReg64 (.gpr 3) (setupResult s)).advancePC
  have h4 : Step base (n + 4) a3 a4 := by
    have step := stepAt (s := a3) newImage running ⟨n + 4, by dsimp [n]; omega⟩ p3 d4 trivial
    have effect : (program base).evalInst (.addSubImm .W64 .ADD (.gpr 3) .sp 104 false) a3 = a4 := by
      simp [Program.evalInst, execInstWithSvc, execAddSubImm, State.readReg, State.writeReg,
        evalAddSub, AddWithCarry64, BitVec.setWidth_add]
      rw [BitVec.add_comm]
      rfl
    exact effect ▸ step
  have p4 : a4.pc = atSite base (lookupSite call).val := by
    change a3.pc + 4#64 = _
    rw [p3]
    have following := nextPC base (n + 4)
    change atSite base (n + 4) + 4#64 = _ at following
    rw [following]
    exact congrArg (atSite base) (show n + 4 + 1 = (lookupSite call).val from setup_call call)
  refine ⟨a4, ?_, p4, running, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  exact .next h0 (.next h1 (.next h2 (.next h3 (.next h4 (.done a4)))))

theorem lookup_reload {base : Address} {s : State} (call : Fin 3)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = atSite base ((lookupSite call).val + 1))
    (aligned : s.spAligned = true)
    (readable : s.mem.canRead (setupResult s) 8 = true) :
    Step base ((lookupSite call).val + 1) s
      ((s.writeReg64 .x0 (s.mem.read64 (setupResult s))).advancePC) (some ⟨setupResult s,8,false⟩) := by
  let n := (lookupSite call).val + 1
  have bound : ∀ k : Fin 3, (lookupSite k).val + 1 < words.length := by decide +kernel
  let instr := Instr.ldr .W64 .X64 false .x0 (.Offset .sp 104#64)
  have decoded : instructions[n]! = instr := by
    have all : ∀ k : Fin 3, instructions[(lookupSite k).val + 1]! =
        Instr.ldr .W64 .X64 false .x0 (.Offset .sp 104#64) := by decide +kernel
    exact all call
  have grant : granted s instr := readable
  have step := stepAt image running ⟨n, bound call⟩ pc decoded grant
  have effect : (program base).evalInst instr s =
      (s.writeReg64 .x0 (s.mem.read64 (setupResult s))).advancePC := by
    have r : s.mem.canRead (s.sp + 104#64) 8 = true := readable
    simp [instr, Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, State.readReg64, State.writeReg, aligned,
      setupResult, Memory.readSized, r]
  exact effect ▸ step

def jumpToLookup (base : Address) (s : State) : State :=
  (s.writeReg64 .lr (s.pc + 4)).setPC (outboundBase base)

theorem lookup_resumes {base : Address} {count extent : Nat} {s : State} (call : Fin 3)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = atSite base (lookupSite call).val)
    (entry : ListOutbound.ARM64.Entry (outboundBase base) count extent (jumpToLookup base s))
    (resultSlot : s.readReg64 (.gpr 3) = setupResult s)
    (resultReadable : s.mem.canRead (setupResult s) 8 = true)
    (aligned : s.spAligned = true)
    (apart : ∀ j : Fin 8, ¬ CodeByte base (setupResult s + BitVec.ofNat 64 j.val)) :
    ∃ t, Retires base ([(atSite base (lookupSite call).val,none)] ++
      ListOutbound.ARM64.callTrace (outboundBase base) (jumpToLookup base s) ++
      [(atSite base ((lookupSite call).val+1),some ⟨setupResult s,8,false⟩)]) s t ∧
      t.pc = atSite base ((lookupSite call).val + 2) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write64 (setupResult s) (ListOutbound.ARM64.resultWord (jumpToLookup base s)) ∧
      t.readReg64 .x0 = ListOutbound.ARM64.resultWord (jumpToLookup base s) ∧
      High s t := by
  let entered := jumpToLookup base s
  let returned := ListOutbound.ARM64.afterReturn entered
  let value := ListOutbound.ARM64.resultWord entered
  have jump : Retires base [(s.pc, none)] s entered := linked_lookup_branch call image pc running
  obtain ⟨lookup, _, _, _, _⟩ := linked_lookup_return entry
  have returns : returned.pc = atSite base ((lookupSite call).val + 1) := by
    change s.pc + 4 = _
    rw [pc]
    exact nextPC base (lookupSite call).val
  have memory : returned.mem = s.mem.write64 (setupResult s) value := by
    change s.mem.write64 (s.readReg64 (.gpr 3)) value = _
    rw [resultSlot]
  have readable : returned.mem.canRead (setupResult returned) 8 = true := by
    have sameResult : setupResult returned = setupResult s := rfl
    rw [memory, sameResult]
    exact write64_readable _ _ _ _ _ resultReadable
  have newImage : HasImage base returned.mem := by
    rw [memory]
    exact write64_code _ image apart
  have reload := lookup_reload call newImage running returns aligned readable
  unfold Step at reload
  let t := (returned.writeReg64 .x0 (returned.mem.read64 (setupResult returned))).advancePC
  have advances : t.pc = atSite base ((lookupSite call).val + 2) := by
    change returned.pc + 4 = _
    rw [returns]
    exact nextPC base ((lookupSite call).val + 1)
  rw [pc] at jump
  refine ⟨t,(jump.append lookup).append reload, advances, running, rfl, memory, ?_, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  change returned.mem.read64 (setupResult returned) = _
  have sameResult : setupResult returned = setupResult s := rfl
  rw [memory, sameResult, VarintLength.ARM64.read64_after_write64]

end Libp2p.KeepOutbound.ARM64
