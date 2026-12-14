import Proofs.IdxAddARM64Rounds

namespace Libp2p.IdxAdd.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compare_carry)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option linter.unusedSimpArgs false

def startSites : List Nat := [0,1,2,3,4] ++ roundsSites 64 ++ [12]
def endSites : List Nat := [19,20,21]

def probeSites : List Nat → List Nat
  | [] => []
  | _ :: rest => [13,14] ++ (if rest.isEmpty then [] else [15,16,17,18]) ++ probeSites rest

structure Invariant (base : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = base + 52
  live : t.status = .Running
  mem : t.mem = s.mem
  index : t.readReg64 .x0 = s.readReg64 .x0
  slots : t.readReg64 .x1 = BitVec.ofNat 64 q.slots
  value : t.readReg64 .x2 = q.value.setWidth 64
  cursor : t.readReg64 .x4 = BitVec.ofNat 64 i
  link : t.readReg64 .lr = s.readReg64 .lr

private theorem setup_end {base : Word} {s u : State} {q : Request} {cells : Cells} {y : Word}
    (entry : CallBoundary base s q cells)
    (done : Partial base s q u y (q.hash.toNat % q.slots) 0) :
    Located base u [12] ∧ Invariant base s q (roll u [12]) q.home ∧
      observePath u [12] = [(base + 48, [])] := by
  have pc : u.pc = base + 48#64 := done.pc
  have mem : u.mem = s.mem := done.mem
  have running : u.status = .Running := done.live
  have finish : Located base u [12] := by
    simp [Located, permitted, instructions, pc, mem, running, entry.code]
  have result : Invariant base s q (roll u [12]) q.home := by
    constructor <;> simp [roll, stepEffect, write, pc, mem, running, done.pc, done.live, done.mem,
      done.entry, done.link, done.slots, done.index, done.rem, Request.home, Request.value,
      BitVec.ofNat_add, BitVec.add_assoc]
  exact ⟨finish, result, by simp [observePath, instructions, accesses, pc]⟩

theorem setup {base : Word} {s : State} {q : Request} {cells : Cells}
    (entry : CallBoundary base s q cells) :
    Located base s startSites ∧ Invariant base s q (roll s startSites) q.home ∧
      observePath s startSites = setupTrace base (s.readReg64 .x1) := by
  let lead := [0,1,2,3,4]
  let t := roll s lead
  have h1 : s.mem.canRead (s.readReg64 (.gpr 1#5) + 8#64) 8 = true := entry.readHash
  have h2 : s.mem.canRead (s.readReg64 (.gpr 1#5) + 16#64) 8 = true := entry.readEntry
  have h3 : s.mem.read64 (s.readReg64 (.gpr 1#5) + 8#64) = q.hash := entry.hashWord
  have h4 : s.mem.read64 (s.readReg64 (.gpr 1#5) + 16#64) = BitVec.ofNat 64 q.entry := entry.entryWord
  have loc : Located base s lead := by
    simp [lead, Located, stepEffect, load, write, instructions, permitted, evalAddrMode,
      Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, entry.start, entry.running, entry.code,
      entry.readCount, h1, h2, BitVec.add_assoc]
  have partialState : Partial base s q t q.hash 0 64 := by
    constructor <;> simp [lead, t, roll, stepEffect, load, write, Reg.x0, Reg.x1, Reg.x2,
      Reg.x3, Reg.x4, Reg.x5, Reg.lr, entry.start, entry.running, entry.countWord, h3, h4, BitVec.add_assoc]
  have observed : observePath s lead = [(base, [.read (s.readReg64 .x1 + 8) 8]),
      (base + 4, [.read (s.readReg64 .x1 + 16) 8]), (base + 8, [.read (s.readReg64 .x1) 8]),
      (base + 12, []), (base + 16, [])] := by
    simp [lead, observePath, stepEffect, instructions, accesses, evalAddrMode, load, write,
      Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, entry.start, BitVec.add_assoc]
  obtain ⟨path, ⟨y, done⟩, trace⟩ := rounds entry partialState entry.valid.positive (Nat.le_refl _)
  rw [reduce_hash _ entry.valid.positive] at done
  obtain ⟨finish, result, last⟩ := setup_end entry done
  unfold startSites
  rw [roll_append, roll_append, observe_append, observe_append, roll_append]
  refine ⟨(loc.append path).append (by rw [roll_append]; exact finish), result, ?_⟩
  change observePath s lead ++ observePath t (roundsSites 64) ++ observePath (roll t (roundsSites 64)) [12] = _
  rw [observed, trace, last]
  rfl

structure Exit (base : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = base + 76
  live : t.status = .Running
  mem : t.mem = s.mem
  index : t.readReg64 .x0 = s.readReg64 .x0
  value : t.readReg64 .x2 = q.value.setWidth 64
  cursor : t.readReg64 .x4 = BitVec.ofNat 64 i
  link : t.readReg64 .lr = s.readReg64 .lr

theorem scan {base : Word} {s t : State} {q : Request} {cells : Cells} {i found : Nat} {path : List Nat}
    (entry : CallBoundary base s q cells) (inv : Invariant base s q t i)
    (search : Search q.slots cells i path found) :
    Located base t (probeSites path) ∧ Exit base s q (roll t (probeSites path)) found ∧
      observePath t (probeSites path) = probeTrace base (s.readReg64 .x0) path := by
  induction search generalizing t with
  | @vacant i bound empty =>
    have ptr : t.readReg64 .x0 + (t.readReg64 .x4 <<< (2 : Nat)) = slot (s.readReg64 .x0) i := by
      rw [inv.index, inv.cursor, address]
    have read := entry.readSlot i bound
    have value := (entry.table i bound).trans empty
    refine ⟨?_, ?_, ?_⟩
    · simp [probeSites, Located, stepEffect, write, instructions, permitted, evalAddrMode,
        extendVal, inv.mem, inv.live, inv.pc, entry.code, ptr, read, BitVec.add_assoc]
    · constructor <;> simp [probeSites, roll, stepEffect, write, inv.mem, inv.live, inv.pc,
        inv.index, inv.cursor, address, value, inv.value, inv.link, BitVec.add_assoc]
    · simp [probeSites, probeTrace, observePath, stepEffect, instructions, accesses, evalAddrMode,
        extendVal, write, inv.pc, ptr, BitVec.add_assoc]
  | @occupied i rest found bound busy tail ih =>
    have notNil : rest.isEmpty = false := by cases tail <;> rfl
    have read := entry.readSlot i bound
    have value := entry.table i bound
    have ne : (cells i).setWidth 64 ≠ 0#64 := by
      intro h
      have e := congrArg (fun v : Word => v.setWidth 32) h
      apply busy
      simpa only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using e
    have next : (if (VarintLength.ARM64.compareFlags (BitVec.ofNat 64 i + 1#64) (BitVec.ofNat 64 q.slots)).c then
        0#64 else BitVec.ofNat 64 i + 1#64) = BitVec.ofNat 64 (advance q.slots i) := by
      have h := entry.valid.slotsFit
      have inc : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := (BitVec.ofNat_add i 1).symm
      rw [compare_carry, inc, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show q.slots < 2^64 by omega), Nat.mod_eq_of_lt (show i+1 < 2^64 by omega)]
      unfold advance
      simp only [decide_eq_true_eq]
      split <;> split <;> first | rfl | omega
    let head := [13,14,15,16,17,18]
    have loc : Located base t head := by
      simp [head, Located, stepEffect, write, instructions, permitted, evalAddrMode,
        extendVal, inv.mem, inv.live, inv.pc, inv.index, inv.cursor, address, entry.code, value, ne,
        read, BitVec.add_assoc, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    have flag (u : State) (f : PState) : (u.setPState f).advancePC.pstate = f := rfl
    have after : Invariant base s q (roll t head) (advance q.slots i) := by
      constructor <;> simp [head, roll, stepEffect, write, inv.mem, inv.live, inv.pc, inv.index,
        inv.cursor, address, value, ne, inv.value, inv.link, inv.slots, flag, next, BitVec.add_assoc,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    obtain ⟨later, outcome, trace⟩ := ih after
    simp only [probeSites, notNil, Bool.false_eq_true, if_false, probeTrace]
    change Located base t (head ++ probeSites rest) ∧ Exit base s q (roll t (head ++ probeSites rest)) found ∧
      observePath t (head ++ probeSites rest) = _
    refine ⟨loc.append later, by rw [roll_append]; exact outcome, ?_⟩
    rw [observe_append, trace]
    simp [head, observePath, stepEffect, write, instructions, accesses, evalAddrMode, extendVal, inv.mem,
      inv.pc, inv.index, inv.cursor, address, value, ne, BitVec.add_assoc,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]

end Libp2p.IdxAdd.ARM64
