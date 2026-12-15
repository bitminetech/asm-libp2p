import Proofs.StreamFindProtoX86_64Segments
import Proofs.StreamFindProtoReference
import Requirements.StreamFindProtoX86_64Equal

namespace Libp2p.StreamFindProto.X86_64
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
  comparePath [14, 15] (fun _ _ => [16, 17, 18, 19]) [20, 21] 0 0 xs ys

def loopSites (q : Request) (rows : List Entry) : List Nat :=
  scan (name q) 0 [9, 10, 25] (fun _ => [9, 10, 11, 12]) [13] [14, 15]
    (fun _ _ => [16, 17, 18, 19]) [20, 21] [22, 23, 24] 0 (rows.map Entry.name)

structure Invariant (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = b + 37#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  cursor : t.regs.r8 = (record (s.regs.rdi) q i)
  limit : t.regs.r9 = BitVec.ofNat 64 q.entries.length
  count : t.regs.r10 = BitVec.ofNat 64 q.count
  data : t.regs.rsi = (proposal (s.regs.rsi) q)
  index : t.regs.rdi = BitVec.ofNat 64 i

structure BytesAt (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i j : Nat) : Prop where
  pc : t.rip = b + 49#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  cursor : t.regs.r8 = (record (s.regs.rdi) q i)
  limit : t.regs.r9 = BitVec.ofNat 64 q.entries.length
  count : t.regs.r10 = BitVec.ofNat 64 q.count
  data : t.regs.rsi = (proposal (s.regs.rsi) q)
  index : t.regs.rdi = BitVec.ofNat 64 i
  pos : t.regs.rcx = BitVec.ofNat 64 j

structure Advance (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = b + 74#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  cursor : t.regs.r8 = (record (s.regs.rdi) q i)
  limit : t.regs.r9 = BitVec.ofNat 64 q.entries.length
  count : t.regs.r10 = BitVec.ofNat 64 q.count
  data : t.regs.rsi = (proposal (s.regs.rsi) q)
  index : t.regs.rdi = BitVec.ofNat 64 i

structure Found (b : Word) (s : Cpu) (value : Word) (t : Cpu) : Prop where
  pc : t.rip = b + 93#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  valueAt : t.regs.rdi = value

theorem empty {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    (last : i = q.entries.length) :
    let path := [9, 10, 25]
    let _p := (record (s.regs.rdi) q i)
    Located rights b t path ∧ Found b s sentinel (roll t path) ∧
    eventPath t path = [plain b 37 3,plain b 40 2,plain b 86 7] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, last]

theorem startBytes {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : (s.mem.readSize .q) (record (s.regs.rdi) q i) = BitVec.ofNat 64 e.length) (length : e.length = q.count) :
    let path := [9, 10, 11, 12, 13]
    let p := (record (s.regs.rdi) q i)
    Located rights b t path ∧ BytesAt b s q (roll t path) i 0 ∧
    eventPath t path = [plain b 37 3,plain b 40 2,⟨b+42,3,some (p,8),none⟩,plain b 45 2,plain b 47 2] := by
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 q.entries.length :=
    mt (eq_word (by have := entry.valid.limit; omega) (by have := entry.valid.limit; omega)).mp (by omega)
  have eq : BitVec.ofNat 64 e.length = BitVec.ofNat 64 q.count := by
    simp only [ne_eq, eq_word (i := e.length) (j := q.count) (by have := length_bound entry.valid inside; omega) (by have := count_bound entry.valid; omega)]
    exact length
  have can := (entry.row i bound).1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, ne, read, eq, can]

theorem wrongLength {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : (s.mem.readSize .q) (record (s.regs.rdi) q i) = BitVec.ofNat 64 e.length) (length : e.length ≠ q.count) :
    let path := [9, 10, 11, 12]
    let p := (record (s.regs.rdi) q i)
    Located rights b t path ∧ Advance b s q (roll t path) i ∧
    eventPath t path = [plain b 37 3,plain b 40 2,⟨b+42,3,some (p,8),none⟩,plain b 45 2] := by
  have ne : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 q.entries.length :=
    mt (eq_word (by have := entry.valid.limit; omega) (by have := entry.valid.limit; omega)).mp (by omega)
  have eq : BitVec.ofNat 64 e.length ≠ BitVec.ofNat 64 q.count := by
    simp only [ne_eq, eq_word (i := e.length) (j := q.count) (by have := length_bound entry.valid inside; omega) (by have := count_bound entry.valid; omega)]
    exact length
  have can := (entry.row i bound).1
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, ne, read, eq, can]

theorem allEqual {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    (last : j = q.count) :
    let path := [14, 15]
    let _p := (record (s.regs.rdi) q i)
    Located rights b t path ∧ Found b s (BitVec.ofNat 64 i) (roll t path) ∧
    eventPath t path = [plain b 49 3,plain b 52 2] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, inv.pos, last]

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

private theorem innerOffset : 74#64 + innerBack = 49#64 := by decide +kernel
private theorem outerOffset : 86#64 + outerBack = 37#64 := by decide +kernel

private def foldWith (d e : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d e (stepEffectWith d e s i) rest

private theorem fold_eq (t : Cpu) (path : List Nat) : foldWith innerBack outerBack t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

set_option linter.unusedVariables false in
private theorem equalByteWith (d e : Val) (innerOffset : 74#64 + d = 49#64) (outerOffset : 86#64 + e = 37#64) {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 128)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    BytesAt b s q (foldWith d e t [14, 15, 16, 17, 18, 19, 20, 21]) i (j+1) := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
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
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen, innerOffset]

theorem equalByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 128)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    let path := [14, 15, 16, 17, 18, 19, 20, 21]
    let p := (record (s.regs.rdi) q i)
    let l := (proposal (s.regs.rsi) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located rights b t path ∧ BytesAt b s q (roll t path) i (j+1) ∧
    eventPath t path = [plain b 49 3,plain b 52 2,⟨b+54,4,some (l,1),none⟩,⟨b+58,6,some (r,1),none⟩,
     plain b 64 3,plain b 67 2,plain b 69 3,plain b 72 2] := by
  have originalRight := right
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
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
  have state := equalByteWith innerBack outerBack innerOffset outerOffset entry inv inside bound small left originalRight matchByte
  rw [fold_eq] at state
  refine ⟨?_, state, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen, innerOffset]

theorem differentByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 128)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x ≠ y) :
    let path := [14, 15, 16, 17, 18, 19]
    let p := (record (s.regs.rdi) q i)
    let l := (proposal (s.regs.rsi) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located rights b t path ∧ Advance b s q (roll t path) i ∧
    eventPath t path = [plain b 49 3,plain b 52 2,⟨b+54,4,some (l,1),none⟩,⟨b+58,6,some (r,1),none⟩,
     plain b 64 3,plain b 67 2] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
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
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen]

set_option linter.unusedVariables false in
private theorem advanceWith (d e : Val) (innerOffset : 74#64 + d = 49#64) (outerOffset : 86#64 + e = 37#64) {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Advance b s q t i) :
    Invariant b s q (foldWith d e t [22, 23, 24]) (i+1) := by
  constructor <;> simp [foldWith, Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, record_next, BitVec.ofNat_add, outerOffset]

theorem advance {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Advance b s q t i) :
    let path := [22, 23, 24]
    let _p := (record (s.regs.rdi) q i)
    Located rights b t path ∧ Invariant b s q (roll t path) (i+1) ∧
    eventPath t path = [plain b 74 7,plain b 81 3,plain b 84 2] := by
  dsimp only
  have state := advanceWith innerBack outerBack innerOffset outerOffset entry inv
  rw [fold_eq] at state
  refine ⟨?_, state, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.limit, inv.count, inv.data, inv.index, record_next, BitVec.ofNat_add, outerOffset]

end Libp2p.StreamFindProto.X86_64
