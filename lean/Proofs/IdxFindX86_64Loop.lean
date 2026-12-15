import Proofs.IdxFindX86_64Segments
import Proofs.IdxFindReference
import Requirements.IdxFindX86_64Equal

namespace Libp2p.IdxFind.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

structure Ready (base : Val) (s : Cpu) (_q : Request) (m : Mem) : Prop where
  code : ImageLoaded base m
  link : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  outside : ∀ a, ¬Region s.regs.rdx 8 a → m.read a = s.mem.read a

theorem Ready.update {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m n : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q)
    (same : ∀ a, ¬Region s.regs.rdx 8 a → n.read a = m.read a) :
    Ready base s q n := by
  constructor
  · unfold ImageLoaded
    rw [← r.code]
    unfold memoryImage
    apply List.map_congr_left
    intro i inside
    apply congrArg UInt8.ofBitVec
    exact same _ (fun h => (entry.separate _ h).1 ⟨i,List.mem_range.mp inside,rfl⟩)
  · rw [← r.link]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    exact same _ (fun h => (entry.separate _ h).2.2.2 ⟨i,hi,rfl⟩)
  · exact fun a h => (same a h).trans (r.outside a h)

theorem Ready.size {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q) (v : Val) :
    Ready base s q (m.writeSize .q s.regs.rdx v) := by
  apply r.update entry
  intro a h
  apply patchOutside
  rintro ⟨i,hi,eq⟩
  exact h ⟨i,by omega,eq⟩

private theorem eqFlag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]


private theorem neFlag (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) := by
  change (!Cc.eval .e (Flags.sub .q a b f)) = _
  rw [eqFlag]

def byteSites (xs ys : Bytes) : List Nat :=
  comparePath [15, 16] (fun _ _ => [17, 18, 19, 20]) [21, 22] 0 0 xs ys

def loopSites (q : Request) (rows : List Entry) : List Nat :=
  scan (name q) 0 [1, 2, 3, 4, 5, 28] (fun _ => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]) [14] [15, 16]
    (fun _ _ => [17, 18, 19, 20]) [21, 22] [23, 24, 25, 26, 27] (fun _ => 0) 0 (rows.map Entry.name)

structure Invariant (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = b + 4#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  slot : t.regs.r9 = BitVec.ofNat 64 (pos q i)
  data : t.regs.rsi = s.regs.rsi
  job : t.regs.rdi = s.regs.rdi

structure BytesAt (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i j : Nat) : Prop where
  pc : t.rip = b + 48#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  slot : t.regs.r9 = BitVec.ofNat 64 (pos q i)
  data : t.regs.rsi = s.regs.rsi
  job : t.regs.rdi = s.regs.rdi
  cursor : t.regs.r8 = record s.regs.rdi q i
  index : t.regs.r10 = BitVec.ofNat 64 (row q i)
  pos : t.regs.rcx = BitVec.ofNat 64 j

structure Advance (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = b + 75#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  slot : t.regs.r9 = BitVec.ofNat 64 (pos q i)
  data : t.regs.rsi = s.regs.rsi
  job : t.regs.rdi = s.regs.rdi

structure Found (b : Word) (s : Cpu) (value : Word) (t : Cpu) : Prop where
  pc : t.rip = b + 97#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  valueAt : t.regs.r10 = value

private theorem logic_e (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .e (Flags.logic .q a af f) = decide (a = 0#64) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

private theorem trunc_slot (v : Val) :
    Value.trunc .d v = (v.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
  unfold ShellEntry.index
  omega

private theorem cell_addr (state : Word) (q : Request) (i : Nat) :
    BitVec.ofNat 64 q.index + (state + BitVec.ofNat 64 (pos q i) * 4#64) =
    cell state q i := by
  rw [cell,BitVec.ofNat_add,BitVec.ofNat_mul,←BitVec.add_assoc,
    BitVec.add_comm (BitVec.ofNat 64 q.index),BitVec.add_assoc]

private theorem row_addr (state : Word) (q : Request) (i : Nat) (e : Entry)
    (atRow : row q i = e.index) :
    BitVec.ofNat 64 q.stride * BitVec.ofNat 64 e.index + (BitVec.ofNat 64 q.table + state) =
      record state q i := by
  rw [record,atRow,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.mul_comm,BitVec.add_comm,
    BitVec.add_comm (BitVec.ofNat 64 q.table),BitVec.add_assoc]

theorem empty {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    (last : i = q.entries.length)
    (vacant : (s.mem.readSize .d (cell s.regs.rdi q i)).setWidth 32 = 0) :
    let path := [1, 2, 3, 4, 5, 28]
    let state := s.regs.rdi
    let p := s.regs.rsi
    Located rights b t path ∧ Found b s sentinel (roll t path) ∧
    eventPath t path = [⟨b+4,3,some (p,8),none⟩,plain b 7 3,⟨b+10,4,some (cell state q q.entries.length,4),none⟩,plain b 14 3,plain b 17 2,plain b 90 7] := by
  have g0 := entry.header 0 (by decide)
  simp at g0
  have idx := entry.data.1
  have grant := entry.slot i
  subst i
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.job, inv.data, inv.slot, logic_e,
      idx, g0, trunc_slot, cell_addr, grant, vacant]

theorem startBytes {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (atRow : row q i = e.index)
    (used : (s.mem.readSize .d (cell s.regs.rdi q i)).setWidth 32 = BitVec.ofNat 32 (e.index+1))
    (read : s.mem.readSize .q (record s.regs.rdi q i) = BitVec.ofNat 64 e.length)
    (length : e.length = q.count) :
    let path := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
    let state := s.regs.rdi
    let p := s.regs.rsi
    Located rights b t path ∧ BytesAt b s q (roll t path) i 0 ∧
    eventPath t path = [⟨b+4,3,some (p,8),none⟩,plain b 7 3,⟨b+10,4,some (cell state q i,4),none⟩,plain b 14 3,plain b 17 2,plain b 19 3,⟨b+22,4,some (p+24,8),none⟩,plain b 26 4,⟨b+30,4,some (p+16,8),none⟩,plain b 34 3,⟨b+37,3,some (record state q i,8),none⟩,⟨b+40,4,some (p+40,8),none⟩,plain b 44 2,plain b 46 2] := by
  have g0 := entry.header 0 (by decide)
  simp at g0
  have idx := entry.data.1
  have grant := entry.slot i
  have eq : BitVec.ofNat 64 e.length = BitVec.ofNat 64 q.count := by
    simp only [ne_eq, eq_word (i := e.length) (j := q.count) (by have := length_bound entry.valid inside; omega) (by have := count_bound entry.valid; omega)]
    exact length
  have can := (entry.row i bound).1
  obtain ⟨wide,nz⟩ := cell_word (entry_small entry.valid inside)
  simp at nz
  have address := row_addr s.regs.rdi q i e atRow
  have g2 := entry.header 2 (by decide)
  have g3 := entry.header 3 (by decide)
  have g5 := entry.header 5 (by decide)
  obtain ⟨_,_,table,stride,_,count,_,_⟩ := entry.data
  simp at g2 g3 g5 table stride count
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.job, inv.data, inv.slot, logic_e,
      idx, g0, trunc_slot, cell_addr, grant, used, wide, nz, BitVec.add_sub_cancel, address,
      g2, g3, g5, can, read, eq, atRow, table, stride, count]

theorem wrongLength {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (atRow : row q i = e.index)
    (used : (s.mem.readSize .d (cell s.regs.rdi q i)).setWidth 32 = BitVec.ofNat 32 (e.index+1))
    (read : s.mem.readSize .q (record s.regs.rdi q i) = BitVec.ofNat 64 e.length)
    (length : e.length ≠ q.count) :
    let path := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
    let state := s.regs.rdi
    let p := s.regs.rsi
    Located rights b t path ∧ Advance b s q (roll t path) i ∧
    eventPath t path = [⟨b+4,3,some (p,8),none⟩,plain b 7 3,⟨b+10,4,some (cell state q i,4),none⟩,plain b 14 3,plain b 17 2,plain b 19 3,⟨b+22,4,some (p+24,8),none⟩,plain b 26 4,⟨b+30,4,some (p+16,8),none⟩,plain b 34 3,⟨b+37,3,some (record state q i,8),none⟩,⟨b+40,4,some (p+40,8),none⟩,plain b 44 2] := by
  have g0 := entry.header 0 (by decide)
  simp at g0
  have idx := entry.data.1
  have grant := entry.slot i
  have eq : BitVec.ofNat 64 e.length ≠ BitVec.ofNat 64 q.count := by
    simp only [ne_eq, eq_word (i := e.length) (j := q.count) (by have := length_bound entry.valid inside; omega) (by have := count_bound entry.valid; omega)]
    exact length
  have can := (entry.row i bound).1
  obtain ⟨wide,nz⟩ := cell_word (entry_small entry.valid inside)
  simp at nz
  have address := row_addr s.regs.rdi q i e atRow
  have g2 := entry.header 2 (by decide)
  have g3 := entry.header 3 (by decide)
  have g5 := entry.header 5 (by decide)
  obtain ⟨_,_,table,stride,_,count,_,_⟩ := entry.data
  simp at g2 g3 g5 table stride count
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.job, inv.data, inv.slot, logic_e,
      idx, g0, trunc_slot, cell_addr, grant, used, wide, nz, BitVec.add_sub_cancel, address,
      g2, g3, g5, can, read, eq, atRow, table, stride, count]

theorem allEqual {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    (last : j = q.count) :
    let path := [15, 16]
    let _p := (record (s.regs.rdi) q i)
    Located rights b t path ∧ Found b s (BitVec.ofNat 64 (row q i)) (roll t path) ∧
    eventPath t path = [⟨b+48,4,some (s.regs.rsi+40,8),none⟩,plain b 52 2] := by
  have g5 := entry.header 5 (by decide)
  have count := entry.data.2.2.2.2.2.1
  simp at g5 count
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, g5, count, inv.data, inv.index, inv.pos, last]

private theorem byteValue (x : UInt8) : Value.zext .b (x.toBitVec.setWidth 64) = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.zext, Value.uval, Value.trunc, Size.mask, BitVec.toNat_and]
  rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

private theorem byte_write (x : UInt8) : Value.trunc .d (x.toBitVec.setWidth 64) = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
  have h := x.toBitVec.isLt
  have eq := Nat.and_two_pow_sub_one_eq_mod (x.toBitVec.toNat) 32
  rw [show 2^32 - 1 = 4294967295 by decide, Nat.mod_eq_of_lt (show x.toBitVec.toNat < 2^32 by omega)] at eq
  exact eq

private theorem innerOffset : 75#64 + innerBack = 48#64 := by decide +kernel
private theorem outerOffset : 90#64 + outerBack = 4#64 := by decide +kernel

private def foldWith (d e : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d e (stepEffectWith d e s i) rest

private theorem fold_eq (t : Cpu) (path : List Nat) : foldWith innerBack outerBack t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

set_option linter.unusedVariables false in
private theorem equalByteWith (d e : Val) (innerOffset : 75#64 + d = 48#64) (outerOffset : 90#64 + e = 4#64) {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    BytesAt b s q (foldWith d e t [15, 16, 17, 18, 19, 20, 21, 22]) i (j+1) := by
  have g5 := entry.header 5 (by decide)
  have count := entry.data.2.2.2.2.2.1
  simp at g5 count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  simp [proposal,BitVec.add_assoc,BitVec.add_comm (48#64) (BitVec.ofNat 64 j)] at left leftOk
  have rightOk := (entry.row i inside).2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at right
  have sameByte : x.setWidth 64 = y.setWidth 64 := by
    rw [matchByte]
  have widen (a : Val) : Value.trunc .d (Value.zext .b (s.mem.readSize .b a)) =
      (s.mem.read a).setWidth 64 := by
    have bytes : s.mem.readSize .b a = (s.mem.read a).setWidth 64 := by
      simp [Mem.readSize, Mem.readN, Size.bytes]
    rw [bytes]
    exact (congrArg (Value.trunc .d) (byteValue (UInt8.ofBitVec (s.mem.read a)))).trans (byte_write _)
  constructor <;> simp [foldWith, Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, g5, count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte,proposal,BitVec.add_comm (48#64) (BitVec.ofNat 64 j), BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen, innerOffset]

theorem equalByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    let path := [15, 16, 17, 18, 19, 20, 21, 22]
    let p := (record (s.regs.rdi) q i)
    let l := (proposal (s.regs.rsi) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located rights b t path ∧ BytesAt b s q (roll t path) i (j+1) ∧
    eventPath t path = [⟨b+48,4,some (s.regs.rsi+40,8),none⟩,plain b 52 2,⟨b+54,5,some (l,1),none⟩,⟨b+59,6,some (r,1),none⟩,plain b 65 3,plain b 68 2,plain b 70 3,plain b 73 2] := by
  have originalLeft := left
  have originalRight := right
  have g5 := entry.header 5 (by decide)
  have count := entry.data.2.2.2.2.2.1
  simp at g5 count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  simp [proposal,BitVec.add_assoc,BitVec.add_comm (48#64) (BitVec.ofNat 64 j)] at left leftOk
  have rightOk := (entry.row i inside).2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at right
  have sameByte : x.setWidth 64 = y.setWidth 64 := by
    rw [matchByte]
  have widen (a : Val) : Value.trunc .d (Value.zext .b (s.mem.readSize .b a)) =
      (s.mem.read a).setWidth 64 := by
    have bytes : s.mem.readSize .b a = (s.mem.read a).setWidth 64 := by
      simp [Mem.readSize, Mem.readN, Size.bytes]
    rw [bytes]
    exact (congrArg (Value.trunc .d) (byteValue (UInt8.ofBitVec (s.mem.read a)))).trans (byte_write _)
  dsimp only
  have state := equalByteWith innerBack outerBack innerOffset outerOffset entry inv inside bound small originalLeft originalRight matchByte
  rw [fold_eq] at state
  refine ⟨?_, state, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, g5, count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte,proposal,BitVec.add_comm (48#64) (BitVec.ofNat 64 j), BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen, innerOffset]

theorem differentByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x ≠ y) :
    let path := [15, 16, 17, 18, 19, 20]
    let p := (record (s.regs.rdi) q i)
    let l := (proposal (s.regs.rsi) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located rights b t path ∧ Advance b s q (roll t path) i ∧
    eventPath t path = [⟨b+48,4,some (s.regs.rsi+40,8),none⟩,plain b 52 2,⟨b+54,5,some (l,1),none⟩,⟨b+59,6,some (r,1),none⟩,plain b 65 3,plain b 68 2] := by
  have g5 := entry.header 5 (by decide)
  have count := entry.data.2.2.2.2.2.1
  simp at g5 count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  simp [proposal,BitVec.add_assoc,BitVec.add_comm (48#64) (BitVec.ofNat 64 j)] at left leftOk
  have rightOk := (entry.row i inside).2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (8#64)] at right
  have sameByte : x.setWidth 64 ≠ y.setWidth 64 := by
    intro h; exact matchByte (BitVec.eq_of_toNat_eq (by have a := congrArg BitVec.toNat h; simp only [BitVec.toNat_setWidth] at a; omega))
  have widen (a : Val) : Value.trunc .d (Value.zext .b (s.mem.readSize .b a)) =
      (s.mem.read a).setWidth 64 := by
    have bytes : s.mem.readSize .b a = (s.mem.read a).setWidth 64 := by
      simp [Mem.readSize, Mem.readN, Size.bytes]
    rw [bytes]
    exact (congrArg (Value.trunc .d) (byteValue (UInt8.ofBitVec (s.mem.read a)))).trans (byte_write _)
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, g5, count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte,proposal,BitVec.add_comm (48#64) (BitVec.ofNat 64 j), BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen]

set_option linter.unusedVariables false in
private theorem advanceWith (d e : Val) (innerOffset : 75#64 + d = 48#64) (outerOffset : 90#64 + e = 4#64) {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Advance b s q t i) :
    Invariant b s q (foldWith d e t [23, 24, 25, 26, 27]) (i+1) := by
  have g1 := entry.header 1 (by decide)
  have slots := entry.data.2.1
  simp at g1 slots
  have step : (if BitVec.ofNat 64 (pos q i) + 1 = BitVec.ofNat 64 q.slots then (0 : Word)
      else BitVec.ofNat 64 (pos q i) + 1) = BitVec.ofNat 64 (pos q (i+1)) := by
    have lt := position_bound entry.valid i
    have lim := entry.valid.slots
    rw [step_pos entry.valid]
    have eq : (BitVec.ofNat 64 (pos q i) + 1 = BitVec.ofNat 64 q.slots) ↔ pos q i + 1 = q.slots := by
      change BitVec.ofNat 64 (pos q i) + BitVec.ofNat 64 1 = _ ↔ _
      rw [←BitVec.ofNat_add, ←BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    simp only [eq]
    split <;> simp [BitVec.ofNat_add]
  constructor <;> simp [foldWith, Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.job, inv.slot, inv.data, g1, slots, outerOffset]
  exact step

theorem advance {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Advance b s q t i) :
    let path := [23, 24, 25, 26, 27]
    let _p := (record (s.regs.rdi) q i)
    Located rights b t path ∧ Invariant b s q (roll t path) (i+1) ∧
    eventPath t path = [plain b 75 3,plain b 78 2,⟨b+80,4,some (s.regs.rsi+8,8),none⟩,plain b 84 4,plain b 88 2] := by
  have g1 := entry.header 1 (by decide)
  have slots := entry.data.2.1
  simp at g1 slots
  dsimp only
  have state := advanceWith innerBack outerBack innerOffset outerOffset entry inv
  rw [fold_eq] at state
  refine ⟨?_, state, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.job, inv.slot, inv.data, g1, slots, outerOffset]

end Libp2p.IdxFind.X86_64
