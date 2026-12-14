import Proofs.QEvDropARM64Access
import Proofs.CopyARM64Schedule

namespace Libp2p.QEvDrop.ARM64

open Arm64
open MplexHeader (Span subspan)
open MplexHeader.ARM64.Memory (Agree)
open Copy.ARM64 (Event DataAccess Spares)
open VarintLength.ARM64 (patchState canRead_patch read64_patch write64_commute_patch write8_allPerm)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

private theorem observed_patch (s : State) (peer : Addr) (value : BitVec 8) (inst : Instr) :
    observed (patchState s peer value) inst = observed s inst := by
  cases inst <;> try rfl
  all_goals split <;> rfl

private theorem frame_mode (s : State) (peer : Addr) (value : BitVec 8) (mode : AddrMode) :
    evalAddrMode (patchState s peer value) mode = evalAddrMode s mode := by
  cases mode <;> rfl

private theorem frame_alignment (s : State) (peer : Addr) (value : BitVec 8) (mode : AddrMode) :
    checkAddrSPAligned (patchState s peer value) mode = checkAddrSPAligned s mode := by
  cases mode <;> rfl

private theorem width_word (s : State) (i : Fin 31) (access : DataAccess)
    (member : access ∈ (observed s instructions[i.val]!).2) : access.count = 8 := by
  obtain ⟨i, bound⟩ := i
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
      i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨
      i = 28 ∨ i = 29 ∨ i = 30 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [observed, instructions, List.mem_cons] at member
  all_goals first | subst access; rfl | rcases member with rfl | rfl <;> rfl

private theorem stable_grant (s : State) (i : Fin 31) (peer : Addr) (value : BitVec 8)
    (grant : granted s instructions[i.val]!) (apart : Spares peer (observed s instructions[i.val]!)) :
    granted (patchState s peer value) instructions[i.val]! := by
  constructor
  · intro access member
    rw [observed_patch] at member
    have n := width_word s i access member
    have permission := grant.1 access member
    cases w : access.write
    · simp only [w, Bool.false_eq_true, if_false, n] at permission ⊢
      exact (canRead_patch s.mem access.address peer value (fun j same =>
        apart.2 access member j.val (by rw [n]; exact j.isLt) same.symm)).trans permission
    · simp only [w, if_true, n, patchState, State.setMem, Memory.canWrite, write8_allPerm] at permission ⊢
      exact permission
  · generalize instructions[i.val]! = op at grant ⊢
    cases op <;> try exact grant.2
    all_goals split <;> exact grant.2

private def writeback (s : State) (ptr : Option (Reg × Addr)) : State :=
  match ptr with
  | some (reg, addr) => s.writeReg64 reg addr
  | none => s

private theorem patch_writeback (s : State) (ptr : Option (Reg × Addr)) (peer : Addr) (value : BitVec 8) :
    writeback (patchState s peer value) ptr = patchState (writeback s ptr) peer value := by
  cases ptr with
  | none => rfl
  | some pair => obtain ⟨reg, addr⟩ := pair; cases reg <;> rfl

private theorem stable_load (base : Addr) (s : State) (reg : Reg) (mode : AddrMode)
    (peer : Addr) (value : BitVec 8)
    (spares : Spares peer (observed s (.ldr .W64 .X64 false reg mode))) :
    (program base).evalInst (.ldr .W64 .X64 false reg mode) (patchState s peer value) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false reg mode) s) peer value := by
  let addr := (evalAddrMode s mode).1
  have spared : ∀ i : Fin 8, addr + BitVec.ofNat 64 i.val ≠ peer := by
    intro i eq
    exact spares.2 ⟨addr, 8, false⟩ (by simp [observed, addr, MemWidth.bytes]) i.val i.isLt eq.symm
  have rd := canRead_patch s.mem addr peer value spared
  have bytes := read64_patch s.mem addr peer value spared
  simp only [Program.evalInst, execInstWithSvc, execLdr, frame_alignment, frame_mode]
  generalize h : evalAddrMode s mode = result at rd bytes ⊢
  obtain ⟨address, wb⟩ := result
  simp only [MemWidth.bytes, Memory.readSized, patchState, State.setMem] at rd bytes ⊢
  simp only [addr, h] at rd bytes
  rw [rd]
  split
  · rfl
  · split
    · rfl
    · rw [bytes]
      have stable := patch_writeback s wb peer value
      change ((writeback (patchState s peer value) wb).writeReg .W64 reg (s.mem.read64 address)).advancePC =
        patchState (((writeback s wb).writeReg .W64 reg (s.mem.read64 address)).advancePC) peer value
      rw [stable]
      cases reg <;> rfl

private theorem stable_store (base : Addr) (s : State) (reg : Reg) (mode : AddrMode)
    (peer : Addr) (value : BitVec 8)
    (spares : Spares peer (observed s (.str .X64 reg mode))) :
    (program base).evalInst (.str .X64 reg mode) (patchState s peer value) =
      patchState ((program base).evalInst (.str .X64 reg mode) s) peer value := by
  let addr := (evalAddrMode s mode).1
  have spared : ∀ i : Fin 8, peer ≠ addr + BitVec.ofNat 64 i.val :=
    fun i => spares.2 ⟨addr, 8, true⟩ (by simp [observed, addr, MemWidth.bytes]) i.val i.isLt
  have stableValue : (patchState s peer value).readReg64 reg = s.readReg64 reg := by cases reg <;> rfl
  have perms : (s.mem.write8 peer value).canWrite addr 8 = s.mem.canWrite addr 8 := by
    simp only [Memory.canWrite, write8_allPerm]
  have mem := write64_commute_patch s.mem addr peer (s.readReg64 reg) value spared
  simp only [Program.evalInst, execInstWithSvc, execStr, frame_alignment, frame_mode, stableValue]
  generalize h : evalAddrMode s mode = result at perms mem ⊢
  obtain ⟨address, wb⟩ := result
  simp only [MemWidth.bytes, Memory.writeSized, patchState, State.setMem] at perms mem ⊢
  simp only [addr, h] at perms mem
  rw [perms]
  split
  · rfl
  · split
    · rfl
    · rw [mem]
      exact congrArg State.advancePC (patch_writeback (s.setMem (s.mem.write64 address (s.readReg64 reg)))
        wb peer value)

private theorem stable_store_pair (base : Addr) (s : State) (left right : Reg) (mode : AddrMode)
    (peer : Addr) (value : BitVec 8)
    (spares : Spares peer (observed s (.stp .W64 left right mode))) :
    (program base).evalInst (.stp .W64 left right mode) (patchState s peer value) =
      patchState ((program base).evalInst (.stp .W64 left right mode) s) peer value := by
  let addr := (evalAddrMode s mode).1
  have first : ∀ i : Fin 8, peer ≠ addr + BitVec.ofNat 64 i.val :=
    fun i => spares.2 ⟨addr, 8, true⟩ (by simp [observed, addr]) i.val i.isLt
  have second : ∀ i : Fin 8, peer ≠ addr + 8#64 + BitVec.ofNat 64 i.val :=
    fun i => spares.2 ⟨addr + 8, 8, true⟩ (by simp [observed, addr]) i.val i.isLt
  have stableValue (r : Reg) : (patchState s peer value).readReg64 r = s.readReg64 r := by
    cases r <;> rfl
  have perms (p : Addr) : (s.mem.write8 peer value).canWrite p 8 = s.mem.canWrite p 8 := by
    simp only [Memory.canWrite, write8_allPerm]
  have mem :
      (((s.mem.write8 peer value).write64 addr (s.readReg64 left)).write64 (addr + 8#64) (s.readReg64 right)) =
      (((s.mem.write64 addr (s.readReg64 left)).write64 (addr + 8#64) (s.readReg64 right)).write8 peer value) := by
    rw [write64_commute_patch _ _ _ _ _ first, write64_commute_patch _ _ _ _ _ second]
  simp only [Program.evalInst, execInstWithSvc, execStp, frame_alignment, frame_mode, stableValue]
  generalize h : evalAddrMode s mode = result at mem ⊢
  obtain ⟨address, wb⟩ := result
  simp only [MemWidth.bytes, Memory.writeSized, patchState, State.setMem, addr, h] at mem ⊢
  simp only [perms]
  split
  · rfl
  · split
    · rfl
    · rw [mem]
      exact congrArg State.advancePC (patch_writeback
        (s.setMem ((s.mem.write64 address (s.readReg64 left)).write64 (address + 8#64) (s.readReg64 right)))
        wb peer value)

private theorem stable_load_pair (base : Addr) (s : State) (left right : Reg) (mode : AddrMode)
    (peer : Addr) (value : BitVec 8)
    (spares : Spares peer (observed s (.ldp .W64 false left right mode))) :
    (program base).evalInst (.ldp .W64 false left right mode) (patchState s peer value) =
      patchState ((program base).evalInst (.ldp .W64 false left right mode) s) peer value := by
  let addr := (evalAddrMode s mode).1
  have first : ∀ i : Fin 8, addr + BitVec.ofNat 64 i.val ≠ peer := fun i same =>
    spares.2 ⟨addr, 8, false⟩ (by simp [observed, addr]) i.val i.isLt same.symm
  have second : ∀ i : Fin 8, addr + 8#64 + BitVec.ofNat 64 i.val ≠ peer := fun i same =>
    spares.2 ⟨addr + 8, 8, false⟩ (by simp [observed, addr]) i.val i.isLt same.symm
  have rd0 := canRead_patch s.mem addr peer value first
  have rd1 := canRead_patch s.mem (addr + 8#64) peer value second
  have val0 := read64_patch s.mem addr peer value first
  have val1 := read64_patch s.mem (addr + 8#64) peer value second
  simp only [Program.evalInst, execInstWithSvc, execLdp, frame_alignment, frame_mode]
  generalize h : evalAddrMode s mode = result at rd0 rd1 val0 val1 ⊢
  obtain ⟨address, wb⟩ := result
  simp only [MemWidth.bytes, Memory.readSized, patchState, State.setMem, addr, h, Bool.false_eq_true,
    if_false] at rd0 rd1 val0 val1 ⊢
  rw [rd0, rd1]
  split
  · rfl
  · split
    · rfl
    · rw [val0, val1]
      have stable := patch_writeback s wb peer value
      change (((writeback (patchState s peer value) wb).writeReg .W64 left
          (s.mem.read64 address)).writeReg .W64 right (s.mem.read64 (address + 8#64))).advancePC =
        patchState ((((writeback s wb).writeReg .W64 left (s.mem.read64 address)).writeReg .W64 right
          (s.mem.read64 (address + 8#64))).advancePC) peer value
      rw [stable]
      cases left <;> cases right <;> rfl

set_option maxHeartbeats 2400000 in
private theorem caller_eval_patch (base : Addr) (s : State) (i : Fin 31) (peer : Addr) (value : BitVec 8)
    (apart : Spares peer (observed s instructions[i.val]!)) :
    (program base).evalInst instructions[i.val]! (patchState s peer value) =
      patchState ((program base).evalInst instructions[i.val]! s) peer value := by
  obtain ⟨i, bound⟩ := i
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨
      i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨
      i = 28 ∨ i = 29 ∨ i = 30 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stable_store_pair base s _ _ _ peer value apart
  · rfl
  · exact stable_load base s _ _ peer value apart
  · exact stable_load base s _ _ peer value apart
  · rfl
  · rfl
  · change (if s.readReg64 .x1 == 0 then _ else _) =
      patchState (if s.readReg64 .x1 == 0 then _ else _) peer value
    split <;> rfl
  · rfl
  · change (if s.pstate.c then _ else _) =
      patchState (if s.pstate.c then _ else _) peer value
    split <;> rfl
  · exact stable_load base s _ _ peer value apart
  · rfl
  · rfl
  · have commute (target : Addr) : (patchState s peer value).setPC target =
        patchState (s.setPC target) peer value := rfl
    exact commute (s.pc + (-24#64))
  · rfl
  · exact stable_store base s _ _ peer value apart
  · rfl
  · rfl
  · rfl
  · exact stable_store_pair base s _ _ _ peer value apart
  · rfl
  · rfl
  · rfl
  · rfl
  · exact stable_store_pair base s _ _ _ peer value apart
  · rfl
  · exact stable_store_pair base s _ _ _ peer value apart
  · rfl
  · rfl
  · have commute (returnPC target : Addr) : ((patchState s peer value).writeReg64 .lr returnPC).setPC target =
        patchState ((s.writeReg64 .lr returnPC).setPC target) peer value := rfl
    exact commute (s.pc + 4#64) (s.pc + (-78224#64))
  · exact stable_load_pair base s _ _ _ peer value apart
  · rfl

private theorem fetch_patch {base : Addr} {s : State} {a : Addr} {b : BitVec 8}
    (away : ¬ Span s.pc 4 a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  have agree : Agree (patchState s a b).mem s.mem s.pc 4 := by
    intro q member
    have distinct : q ≠ a := fun eq => away (eq ▸ member)
    simp [patchState, State.setMem, Memory.write8, distinct]
  change (program base).fetchMem (patchState s a b).mem s.pc = _
  unfold Program.fetchMem
  rw [agree.canExec, agree.read32]

theorem Step.patch {base : Addr} {s t : State} {event : Event}
    (step : Step base s t event) (peer : Addr) (value : BitVec 8) (safe : Spares peer event) :
    Step base (patchState s peer value) (patchState t peer value) event := by
  cases step with
  | caller i live pc fetched grant =>
    have code : ¬ Span s.pc 4 peer := by
      rintro ⟨j, hj, eq⟩
      exact safe.1 ⟨j, hj⟩ eq.symm
    have moved := Step.caller (s := patchState s peer value) i live pc
      ((fetch_patch code).trans fetched) (stable_grant s i peer value grant safe)
    rw [caller_eval_patch base s i peer value safe, observed_patch] at moved
    exact moved
  | copy location nested =>
    refine .copy location (nested.patch peer value ?_)
    intro actual occurs
    rw [List.mem_singleton] at occurs
    subst actual
    exact safe

end Libp2p.QEvDrop.ARM64
