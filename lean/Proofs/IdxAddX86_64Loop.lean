import Proofs.IdxAddX86_64Rounds

namespace Libp2p.IdxAdd.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def nextSites (slots i : Nat) : List Nat :=
  [17,18,19] ++ if i+1 < slots then [] else [20,21]

def probeSites (slots : Nat) : List Nat → List Nat
  | [] => []
  | i :: rest => [15,16] ++ if rest = [] then [] else nextSites slots i ++ probeSites slots rest

structure Invariant (base : Val) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = base + 50#64
  live : t.ms = none
  mem : t.mem = s.mem
  index : t.regs.rdi = s.regs.rdi
  slots : t.regs.rsi = BitVec.ofNat 64 q.slots
  value : t.regs.r8 = q.value.setWidth 64
  cursor : t.regs.rdx = BitVec.ofNat 64 i
  stack : t.regs.rsp = s.regs.rsp

structure Exit (base : Val) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = base + 68#64
  live : t.ms = none
  mem : t.mem = s.mem
  index : t.regs.rdi = s.regs.rdi
  value : t.regs.r8 = q.value.setWidth 64
  cursor : t.regs.rdx = BitVec.ofNat 64 i
  stack : t.regs.rsp = s.regs.rsp

private theorem emptyFlag (x : BitVec 32) (flags : Flags) :
    Cc.eval .e (Flags.sub .d (x.setWidth 64) 0#64 flags) = (x == 0#32) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    BitVec.sub_zero, widened]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    have e := congrArg (fun a : Val => a.setWidth 32) h
    simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using e
  · intro h
    rw [h]
    rfl

private theorem more : 64#64 + moreDelta = 50#64 := by decide +kernel
private theorem wrap : 68#64 + wrapDelta = 50#64 := by decide +kernel

private theorem busy_loc {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells}
    {i : Nat} (entry : Boundary rights base s q cells) (inv : Invariant base s q t i)
    (bound : i < q.slots) (busy : cells i ≠ 0#32) :
    Located rights base t ([15,16] ++ nextSites q.slots i) := by
  have z : Value.trunc .d 0#64 = 0#64 := by decide
  have ptr : s.regs.rdi + BitVec.ofNat 64 i * 4#64 = slot s.regs.rdi i := rfl
  have read := entry.readIndex i bound
  have state := entry.stateAt i bound
  have below : (BitVec.ofNat 64 i + 1#64).toNat < (BitVec.ofNat 64 q.slots).toNat ↔
      i+1 < q.slots := by
    have h := entry.valid.slotsFit
    rw [← show BitVec.ofNat 64 (i+1) = BitVec.ofNat 64 i + 1#64 from BitVec.ofNat_add _ _,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have cmpNext (f : Flags) :
      Cc.eval .b (Flags.sub .q (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 q.slots) f) =
        decide (i+1 < q.slots) := by
    rw [ShellSize.X86_64.condition_below]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, below])
  let head := [15,16] ++ nextSites q.slots i
  by_cases h : i+1 < q.slots <;>
    simp [head, nextSites, Located, offsets, permits, stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, zero, inv.pc, inv.live, inv.mem,
    inv.index, inv.slots, inv.value, inv.cursor, inv.stack, BitVec.add_assoc, ptr,
    entry.codeImage, read, state, z, emptyFlag, entry.branches.finish, busy, h, cmpNext, more, wrap,
      entry.branches.loop, -ShellSize.X86_64.condition_below]

private def foldWith (d e : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d e (stepEffectWith backDelta d e s i) rest

private theorem busy_state (d e : Val) (more : 64#64 + d = 50#64) (wrap : 68#64 + e = 50#64)
   {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells}
    {i : Nat} (entry : Boundary rights base s q cells) (inv : Invariant base s q t i)
    (bound : i < q.slots) (busy : cells i ≠ 0#32) :
    Invariant base s q (foldWith d e t ([15,16] ++ nextSites q.slots i)) (advance q.slots i) := by
  have z : Value.trunc .d 0#64 = 0#64 := by decide
  have ptr : s.regs.rdi + BitVec.ofNat 64 i * 4#64 = slot s.regs.rdi i := rfl
  have read := entry.readIndex i bound
  have state := entry.stateAt i bound
  have below : (BitVec.ofNat 64 i + 1#64).toNat < (BitVec.ofNat 64 q.slots).toNat ↔
      i+1 < q.slots := by
    have h := entry.valid.slotsFit
    rw [← show BitVec.ofNat 64 (i+1) = BitVec.ofNat 64 i + 1#64 from BitVec.ofNat_add _ _,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have cmpNext (f : Flags) :
      Cc.eval .b (Flags.sub .q (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 q.slots) f) =
        decide (i+1 < q.slots) := by
    rw [ShellSize.X86_64.condition_below]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, below])
  let head := [15,16] ++ nextSites q.slots i
  constructor <;> by_cases h : i+1 < q.slots <;>
    simp [head, nextSites, foldWith, advance, stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, zero, inv.pc, inv.live, inv.mem,
    inv.index, inv.slots, inv.value, inv.cursor, inv.stack, BitVec.add_assoc, ptr,
    entry.codeImage, read, state, z, emptyFlag, entry.branches.finish, busy, h, cmpNext, more, wrap, entry.branches.loop,
      -ShellSize.X86_64.condition_below, BitVec.ofNat_add]

private theorem fold_eq (t : Cpu) (path : List Nat) :
    foldWith moreDelta wrapDelta t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih =>
    rw [foldWith, roll]
    exact ih _

private theorem busy_after {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells}
    {i : Nat} (entry : Boundary rights base s q cells) (inv : Invariant base s q t i)
    (bound : i < q.slots) (busy : cells i ≠ 0#32) :
    Invariant base s q (roll t ([15,16] ++ nextSites q.slots i)) (advance q.slots i) := by
  rw [← fold_eq]
  exact busy_state moreDelta wrapDelta more wrap entry inv bound busy

private theorem busy_events {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells}
    {i : Nat} (entry : Boundary rights base s q cells) (inv : Invariant base s q t i)
    (bound : i < q.slots) (busy : cells i ≠ 0#32) :
    eventPath t ([15,16] ++ nextSites q.slots i) = checkTrace base s.regs.rdi i ++ nextTrace base q.slots i := by
  have z : Value.trunc .d 0#64 = 0#64 := by decide
  have ptr : s.regs.rdi + BitVec.ofNat 64 i * 4#64 = slot s.regs.rdi i := rfl
  have read := entry.readIndex i bound
  have state := entry.stateAt i bound
  have below : (BitVec.ofNat 64 i + 1#64).toNat < (BitVec.ofNat 64 q.slots).toNat ↔
      i+1 < q.slots := by
    have h := entry.valid.slotsFit
    rw [← show BitVec.ofNat 64 (i+1) = BitVec.ofNat 64 i + 1#64 from BitVec.ofNat_add _ _,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have cmpNext (f : Flags) :
      Cc.eval .b (Flags.sub .q (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 q.slots) f) =
        decide (i+1 < q.slots) := by
    rw [ShellSize.X86_64.condition_below]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, below])
  let head := [15,16] ++ nextSites q.slots i
  by_cases h : i+1 < q.slots <;>
    simp [head, nextSites, nextTrace, checkTrace, eventPath, observationAt, plain, instructions,
      sites, stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, zero, inv.pc, inv.live, inv.mem,
    inv.index, inv.slots, inv.value, inv.cursor, inv.stack, BitVec.add_assoc, ptr,
    entry.codeImage, read, state, z, emptyFlag, entry.branches.finish, busy, h, cmpNext, more, wrap, entry.branches.loop, -ShellSize.X86_64.condition_below]

theorem scan {rights : Rights} {base : Val} {s t : Cpu} {q : Request} {cells : Cells}
    {i found : Nat} {path : List Nat} (entry : Boundary rights base s q cells)
    (inv : Invariant base s q t i) (search : Search q.slots cells i path found) :
    Located rights base t (probeSites q.slots path) ∧
    Exit base s q (roll t (probeSites q.slots path)) found ∧
    eventPath t (probeSites q.slots path) = probeTrace base s.regs.rdi q.slots path := by
  have z : Value.trunc .d 0#64 = 0#64 := by decide
  induction search generalizing t with
  | @vacant i bound empty =>
    have ptr : s.regs.rdi + BitVec.ofNat 64 i * 4#64 = slot s.regs.rdi i := rfl
    have read := entry.readIndex i bound
    have state := entry.stateAt i bound
    refine ⟨?_, ?_, ?_⟩
    · simp [probeSites, Located, offsets, permits, stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, zero, inv.pc, inv.live, inv.mem,
        inv.index, inv.slots, inv.value, inv.cursor, inv.stack, BitVec.add_assoc, ptr,
        entry.codeImage, read, state, z, emptyFlag, entry.branches.finish, show (cells i == 0#32) = true from beq_iff_eq.mpr empty]
    · constructor <;> simp [probeSites, roll, stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, zero, inv.pc, inv.live, inv.mem,
        inv.index, inv.slots, inv.value, inv.cursor, inv.stack, BitVec.add_assoc, ptr,
        entry.codeImage, read, state, z, emptyFlag, entry.branches.finish, show (cells i == 0#32) = true from beq_iff_eq.mpr empty]
    · simp [probeSites, probeTrace, checkTrace, eventPath, observationAt, plain, instructions, sites, stepEffectWith, cmp, branch, Cpu.setReg, Cpu.setFlags,
        Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, zero, inv.pc, inv.live, inv.mem,
        inv.index, inv.slots, inv.value, inv.cursor, inv.stack, BitVec.add_assoc, ptr,
        entry.codeImage, read, state, z, emptyFlag, entry.branches.finish]
  | @occupied i rest found bound busy tail ih =>
    change cells i ≠ 0#32 at busy
    have notNil : rest ≠ [] := by cases tail <;> simp
    have ok := busy_loc entry inv bound busy
    have after := busy_after entry inv bound busy
    have trace := busy_events entry inv bound busy
    obtain ⟨loc, out, observed⟩ := ih after
    rw [probeSites, if_neg notNil, ← List.append_assoc, probeTrace, if_neg notNil, ← List.append_assoc,
      roll_append, eventPath_append, trace, observed]
    exact ⟨ok.append loc, out, rfl⟩

end Libp2p.IdxAdd.X86_64
