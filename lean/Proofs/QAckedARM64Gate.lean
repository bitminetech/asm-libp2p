import Proofs.QAckedARM64Setup
import Proofs.QAckedARM64Arithmetic

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open QStreamOf.ARM64 (write load store)

variable [placement : Placement]

set_option linter.unusedSimpArgs false

def lookupMemory (s : State) (q : QStreamOf.Lookup) : Memory :=
  (spent s 13).write64 (slot s 13) (BitVec.ofNat 64 q.result)

omit placement in
theorem lookup_agree (s : State) (q : QStreamOf.Lookup) {p : Val} {n : Nat}
    (apart : Disjoint p n (frame s) 112) : Agree (lookupMemory s q) s.mem p n := by
  apply Agree.write64 (spent_agree s 13 apart)
  intro a member hit
  exact apart a member (subspan (offset := 104) (by decide : 104 + 8 ≤ 112) hit)

theorem lookup_preserves_image {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) : HasImage base (lookupMemory s q) := by
  intro i
  obtain ⟨aligned, execute, bytes⟩ := e.wrapper i
  have reference := (lookup_agree s q e.wrapperFrame).subspan
    (offset := 4 * i.val) (size := 4) (by have := i.isLt; omega)
  exact ⟨aligned, reference.canExec.trans execute, reference.read32.trans bytes⟩

omit placement in
theorem lookup_canRead (s : State) (q : QStreamOf.Lookup) (p : Val) (size : Nat)
    (h : s.mem.canRead p size = true) : (lookupMemory s q).canRead p size = true :=
  write64_canRead _ _ _ _ _ (spent_canRead s 13 p size h)

omit placement in
theorem lookup_canWrite (s : State) (q : QStreamOf.Lookup) (p : Val) (size : Nat) :
    (lookupMemory s q).canWrite p size = s.mem.canWrite p size := by
  unfold lookupMemory
  rw [show ((spent s 13).write64 (slot s 13) (BitVec.ofNat 64 q.result)).canWrite p size =
      (spent s 13).canWrite p size by
    simp only [Memory.canWrite, Memory.write64, VarintLength.ARM64.write8_allPerm],
    spent_canWrite]

theorem lookup_exact {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (h : QStreamOf.ARM64.Exit (ready base s) t (BitVec.ofNat 64 q.result)) :
    t.mem = lookupMemory s q ∧ t.pc = site base 15 ∧ t.sp = frame s ∧
      t.status = s.status ∧ t.readReg64 (.gpr 19) = ack s ∧
      t.readReg64 (.gpr 20) = node s := by
  obtain ⟨_, pc, sp, status, _, memory, _, gprs⟩ := h
  exact ⟨memory, pc, sp, status, gprs 19 (by decide), gprs 20 (by decide)⟩

theorem load_effect (base : Val) (s : State) (dst reg : Reg) (off : Val)
    (align : reg = .sp → s.spAligned = true)
    (grant : s.mem.canRead (s.readReg64 reg + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset reg off)) s =
      load s dst (s.readReg64 reg + off) := by
  by_cases sp : reg = .sp
  · subst reg
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, align rfl, grant, Memory.readSized,
      State.writeReg, load, write]
  · simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, sp, grant, Memory.readSized,
      State.writeReg, load, write]

theorem store_effect (base : Val) (s : State) (src reg : Reg) (off : Val)
    (align : reg = .sp → s.spAligned = true)
    (grant : s.mem.canWrite (s.readReg64 reg + off) 8 = true) :
    (program base).evalInst (.str .X64 src (.Offset reg off)) s =
      store s (s.readReg64 reg + off) (s.readReg64 src) := by
  by_cases sp : reg = .sp
  · subst reg
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, align rfl, grant, Memory.writeSized, store]
  · simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, sp, grant, Memory.writeSized, store]

theorem add_offset_reg (base : Val) (s : State) (dst left right : Reg) :
    (program base).evalInst (.addSubShift .W64 .ADD dst left right .LSL 0) s =
      write s dst (s.readReg64 left + s.readReg64 right) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubShift, State.readReg,
    State.writeReg, evalAddSub, AddWithCarry64, shiftVal, shift64, BitVec.shiftLeft_zero, write]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]

theorem one {base : Val} {s t : State} {event : Access} (i : Fin 32)
    (running : s.status = .Running) (pc : s.pc = site base i) (image : HasImage base s.mem)
    (grant : granted s instructions[i.val]!)
    (step : (program base).evalInst instructions[i.val]! s = t)
    (trace : observed s instructions[i.val]! = event) : Retires base [event] s t := by
  subst t event
  exact .next (caller_step i running pc image grant) (.done _)


def updateTrace (base : Val) (s : State) (q : QStreamOf.Lookup) : List Access :=
  [(site base 15, [(slot s 13, 8, false)]), (site base 16, [])] ++
  (if q.result = 0 then [] else [
    (site base 17, []), (site base 18, [(flight s q, 8, false)]),
    (site base 19, [(ack s + 8#64, 8, false)]), (site base 20, []),
    (site base 21, []), (site base 22, []), (site base 23, [(flight s q, 8, true)])])

def afterLookup (base : Val) (_s : State) (q : QStreamOf.Lookup) (t : State) : State :=
  (write t .x0 (BitVec.ofNat 64 q.result)).setPC (site base 16)

def atUpdate (base : Val) (s : State) (q : QStreamOf.Lookup) (t : State) : State :=
  (afterLookup base s q t).setPC (if q.result = 0 then site base 24 else site base 17)

set_option linter.unusedVariables false in
theorem reaches_update {base : Val} {s t : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) (h : QStreamOf.ARM64.Exit (ready base s) t (BitVec.ofNat 64 q.result)) :
    Retires base
      [(site base 15, [(slot s 13, 8, false)]), (site base 16, [])] t (atUpdate base s q t) := by
  obtain ⟨mem, pc, sp, status, _, _⟩ := lookup_exact h
  have memImage := mem.symm ▸ lookup_preserves_image e
  have run := status.trans e.running
  have over := e.hasFrame
  have mod := e.stackAligned
  have align : t.spAligned = true := (sp_alignment t).mpr (by rw [sp, frame_nat s over]; omega)
  have address : t.readReg64 .sp + 104#64 = slot s 13 := by
    change t.sp + 104#64 = _
    rw [sp]
    rfl
  have read : t.mem.canRead (t.readReg64 .sp + 104#64) 8 = true := by
    rw [address, mem]
    exact lookup_canRead s q _ _ (e.stackRead 13)
  have obs : observed t instructions[15]! = (site base 15, [(slot s 13, 8, false)]) := by
    change (t.pc, [(t.readReg64 .sp + 104#64, 8, false)]) = _
    rw [pc, address]
  have first : Retires base [(site base 15, [(slot s 13, 8, false)])] t (afterLookup base s q t) := by
    apply one 15 run pc memImage
    · refine ⟨?_, fun _ => align⟩
      intro p n w seen
      change (p, n, w) ∈ (observed t instructions[15]!).2 at seen
      rw [obs] at seen
      simp at seen
      obtain ⟨rfl, rfl, rfl⟩ := seen
      rwa [address] at read
    · change (program base).evalInst instructions[15]! t = _
      rw [show instructions[15]! = .ldr .W64 .X64 false .x0 (.Offset .sp 104) by rfl,
        load_effect base t .x0 .sp 104 (fun _ => align) read]
      change load t .x0 (t.readReg64 .sp + 104#64) = _
      rw [address]
      have result : t.mem.read64 (slot s 13) = BitVec.ofNat 64 q.result := by
        rw [mem]; exact VarintLength.ARM64.read64_after_write64 _ _ _
      rw [load, result, afterLookup, write]
      change (t.writeReg64 .x0 _).setPC (t.pc + 4#64) =
        ((t.writeReg64 .x0 _).advancePC).setPC (site base 16)
      rw [pc, pc_next]
      rfl
    · exact obs
  let u := afterLookup base s q t
  have second : Retires base [(site base 16, [])] u (atUpdate base s q t) := by
    apply one 16 (s := u) run rfl memImage
    · change granted u (.cbz .W64 false .x0 32)
      simp [granted, observed]
    · change (if u.readReg64 .x0 == 0#64 then u.setPC (u.pc + 32#64) else u.advancePC) = _
      have result : u.readReg64 .x0 = BitVec.ofNat 64 q.result := by
        simp [u, afterLookup, write, State.setPC, State.advancePC, State.readReg64,
          State.writeReg64, RegFile.read, RegFile.write]
      simp only [result, beq_iff_eq, result_word]
      by_cases found : q.result = 0
      · rw [if_pos found]
        unfold atUpdate
        rw [if_pos found]
        change u.setPC (site base 16 + 32#64) = u.setPC (site base 24)
        congr 1
        unfold site
        rw [BitVec.add_assoc]
        rfl
      · rw [if_neg found]
        unfold atUpdate
        rw [if_neg found]
        change u.setPC (site base 16 + 4#64) = u.setPC (site base 17)
        rw [pc_next]
    · rfl
  exact first.append second

end Libp2p.QAcked.ARM64
