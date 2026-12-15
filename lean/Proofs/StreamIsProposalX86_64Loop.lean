import Proofs.StreamIsProposalX86_64Segments
import Proofs.StreamIsProposalReference
import Requirements.StreamIsProposalX86_64Equal

namespace Libp2p.StreamIsProposal.X86_64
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

theorem eqFlag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]


theorem neFlag (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) := by
  change (!Cc.eval .e (Flags.sub .q a b f)) = _
  rw [eqFlag]

def byteSites (xs ys : Bytes) : List Nat :=
  comparePath [10, 11] (fun _ _ => [12, 13, 14, 15]) [16, 17] 0 0 xs ys

structure BytesAt (b : Word) (s : Cpu) (q : Request) (t : Cpu) (j : Nat) : Prop where
  pc : t.rip = b + 33#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  cursor : t.regs.r8 = (s.regs.rdi)
  count : t.regs.r10 = BitVec.ofNat 64 q.count
  data : t.regs.rsi = (proposal (s.regs.rsi) q)
  flag : t.regs.rdi = 1#64
  pos : t.regs.rcx = BitVec.ofNat 64 j

structure Miss (b : Word) (s : Cpu) (t : Cpu) : Prop where
  pc : t.rip = b + 58#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)

structure Found (b : Word) (s : Cpu) (value : Word) (t : Cpu) : Prop where
  pc : t.rip = b + 60#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  valueAt : t.regs.rdi = value

theorem allEqual {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t j)
    (last : j = q.count) :
    let path := [10, 11]
    let _p := (s.regs.rdi)
    Located rights b t path ∧ Found b s 1#64 (roll t path) ∧
    eventPath t path = [plain b 33 3,plain b 36 2] := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.byte, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.count, inv.data, inv.flag, inv.pos, last]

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

private theorem innerOffset : 58#64 + innerBack = 33#64 := by decide +kernel

private def foldWith (d : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d (stepEffectWith d s i) rest

private theorem fold_eq (t : Cpu) (path : List Nat) : foldWith innerBack t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

private theorem equalByteWith (d : Val) (innerOffset : 58#64 + d = 33#64) {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t j)
    {x y : BitVec 8} (bound : j < q.count) (small : j < q.entry.length)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((s.regs.rdi) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    BytesAt b s q (foldWith d t [10, 11, 12, 13, 14, 15, 16, 17]) (j+1) := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := entry.row j small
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
      entry.branches.byte, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.count, inv.data, inv.flag, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen, innerOffset]

theorem equalByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t j)
    {x y : BitVec 8} (bound : j < q.count) (small : j < q.entry.length)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((s.regs.rdi) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    let path := [10, 11, 12, 13, 14, 15, 16, 17]
    let p := (s.regs.rdi)
    let l := (proposal (s.regs.rsi) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located rights b t path ∧ BytesAt b s q (roll t path) (j+1) ∧
    eventPath t path = [plain b 33 3,plain b 36 2,⟨b+38,4,some (l,1),none⟩,⟨b+42,6,some (r,1),none⟩,
     plain b 48 3,plain b 51 2,plain b 53 3,plain b 56 2] := by
  have originalRight := right
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := entry.row j small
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
  have state := equalByteWith innerBack innerOffset entry inv bound small left originalRight matchByte
  rw [fold_eq] at state
  refine ⟨?_, state, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.byte, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.count, inv.data, inv.flag, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen, innerOffset]

theorem differentByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t j)
    {x y : BitVec 8} (bound : j < q.count) (small : j < q.entry.length)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((s.regs.rdi) + 8#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x ≠ y) :
    let path := [10, 11, 12, 13, 14, 15]
    let p := (s.regs.rdi)
    let l := (proposal (s.regs.rsi) q) + BitVec.ofNat 64 j
    let r := p + 8#64 + BitVec.ofNat 64 j
    Located rights b t path ∧ Miss b s (roll t path) ∧
    eventPath t path = [plain b 33 3,plain b 36 2,⟨b+38,4,some (l,1),none⟩,⟨b+42,6,some (r,1),none⟩,
     plain b 48 3,plain b 51 2] := by
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  have rightOk := entry.row j small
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
  all_goals try apply Miss.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.byte, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.count, inv.data, inv.flag, inv.pos, ne, left, right, leftOk, rightOk, sameByte, BitVec.ofNat_add, BitVec.add_comm (8#64) (BitVec.ofNat 64 j), widen]

end Libp2p.StreamIsProposal.X86_64
