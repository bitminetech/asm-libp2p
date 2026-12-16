import Proofs.DontwantX86_64Segments
import Proofs.DontwantReference
import Requirements.DontwantX86_64Equal

namespace Libp2p.Dontwant.X86_64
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
    exact same _ (fun h => (entry.separate _ (by obtain ⟨k,hk,he⟩ := h; exact ⟨k,by omega,he⟩)).1 ⟨i,List.mem_range.mp inside,rfl⟩)
  · rw [← r.link]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    exact same _ (fun h => (entry.separate _ (by obtain ⟨k,hk,he⟩ := h; exact ⟨k,by omega,he⟩)).2.2.2 ⟨i,hi,rfl⟩)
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

private theorem logic_e (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .e (Flags.logic .q a af f) = decide (a = 0#64) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

private theorem ageFlag (f : Flags) (a b : Val) :
    Cc.eval .ae (Flags.sub .q a b f) = decide (b.toNat ≤ a.toNat) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,ShellSize.X86_64.trunc_quad,BitVec.lt_def]
  apply Bool.eq_iff_iff.mpr
  simp

def byteSites (xs ys : Bytes) : List Nat :=
  comparePath [17, 18] (fun _ _ => [19, 20, 21, 22]) [23, 24] 0 0 xs ys

def loopSites (q : Request) (rows : List Entry) : List Nat :=
  scan q 0 [7, 8, 28, 29] (fun _ => [7, 8, 9, 10, 11]) (fun _ => [12, 13, 14, 15]) [16] [17, 18]
    (fun _ _ => [19, 20, 21, 22]) [23, 24] [25, 26, 27] [30] (fun _ => 0) 0 rows

structure Invariant (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = b + 33#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  slot : t.regs.r9 = BitVec.ofNat 64 (q.entries.length-i)
  data : t.regs.rsi = s.regs.rsi
  job : t.regs.rdi = s.regs.rdi
  cursor : t.regs.r8 = record s.regs.rdi q i

structure BytesAt (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i j : Nat) : Prop where
  pc : t.rip = b + 69#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  slot : t.regs.r9 = BitVec.ofNat 64 (q.entries.length-i)
  data : t.regs.rsi = s.regs.rsi
  job : t.regs.rdi = s.regs.rdi
  cursor : t.regs.r8 = record s.regs.rdi q i
  pos : t.regs.rcx = BitVec.ofNat 64 j

structure Advance (b : Word) (s : Cpu) (q : Request) (t : Cpu) (i : Nat) : Prop where
  pc : t.rip = b + 95#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  slot : t.regs.r9 = BitVec.ofNat 64 (q.entries.length-i)
  data : t.regs.rsi = s.regs.rsi
  job : t.regs.rdi = s.regs.rdi
  cursor : t.regs.r8 = record s.regs.rdi q i

structure Hit (b : Word) (s : Cpu) (t : Cpu) : Prop where
  pc : t.rip = b + 109#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)

structure Found (b : Word) (s : Cpu) (value : Word) (t : Cpu) : Prop where
  pc : t.rip = b + 115#64
  live : t.ms = none
  mem : t.mem = s.mem
  out : t.regs.rdx = (s.regs.rdx)
  stack : t.regs.rsp = (s.regs.rsp)
  valueAt : t.regs.r10 = value

theorem empty {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    (last : i = q.entries.length) :
    let path := [7, 8, 28, 29]
    Located rights b t path ∧ Found b s 0 (roll t path) ∧
    eventPath t path = [plain b 33 3,plain b 36 2,plain b 104 3,plain b 107 2] := by
  subst i
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, entry.branches.hit, logic_e, show Value.trunc .d 1#64 = 1#64 by rfl,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, inv.data]

theorem startBytes {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    {e : Entry} (_inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : s.mem.readSize .q (record s.regs.rdi q i + 8) = BitVec.ofNat 64 e.length)
    (stamp : s.mem.readSize .q (record s.regs.rdi q i) = e.stamp)
    (length : e.length = q.count) (young : live q e) :
    let path := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
    Located rights b t path ∧ BytesAt b s q (roll t path) i 0 ∧
    eventPath t path = [plain b 33 3,plain b 36 2,⟨b+38,4,some (record s.regs.rdi q i+8,8),none⟩,⟨b+42,4,some (s.regs.rdx+8,8),none⟩,plain b 46 2,⟨b+48,7,some (s.regs.rdi+1568,8),none⟩,⟨b+55,3,some (record s.regs.rdi q i,8),none⟩,⟨b+58,7,some (s.regs.rdi+1184,8),none⟩,plain b 65 2,plain b 67 2] := by
  have h := entry.row i bound
  have left := h.1
  have right := h.2.1
  simp at read right
  have nz : BitVec.ofNat 64 (q.entries.length-i) ≠ 0#64 := by
    intro h
    have := (eq_word (i:=q.entries.length-i) (j:=0) (by have := slots entry.valid; omega) (by decide)).mp h
    omega
  have g := entry.args.2
  have g1 := entry.header 1568 (by simp)
  have g2 := entry.header 1184 (by simp)
  have count := entry.data.2.2.2.2.2.1
  have now := entry.data.2.2.1
  have ttl := entry.data.2.2.2.1
  simp at g g1 g2 count now ttl
  unfold live at young
  have check : ¬(q.ttl.toNat ≤ (q.now - e.stamp).toNat) := by rw [BitVec.lt_def] at young; omega
  simp [-Nat.not_le] at check
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply BytesAt.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, entry.branches.hit, logic_e, show Value.trunc .d 1#64 = 1#64 by rfl,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, inv.data, read, left, right, stamp, nz, g, g1, g2, count, now, ttl, length, ageFlag, check]

theorem expired {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    {e : Entry} (_inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : s.mem.readSize .q (record s.regs.rdi q i + 8) = BitVec.ofNat 64 e.length)
    (stamp : s.mem.readSize .q (record s.regs.rdi q i) = e.stamp)
    (length : e.length = q.count) (young : ¬live q e) :
    let path := [7, 8, 9, 10, 11, 12, 13, 14, 15]
    Located rights b t path ∧ Advance b s q (roll t path) i ∧
    eventPath t path = [plain b 33 3,plain b 36 2,⟨b+38,4,some (record s.regs.rdi q i+8,8),none⟩,⟨b+42,4,some (s.regs.rdx+8,8),none⟩,plain b 46 2,⟨b+48,7,some (s.regs.rdi+1568,8),none⟩,⟨b+55,3,some (record s.regs.rdi q i,8),none⟩,⟨b+58,7,some (s.regs.rdi+1184,8),none⟩,plain b 65 2] := by
  have h := entry.row i bound
  have left := h.1
  have right := h.2.1
  simp at read right
  have nz : BitVec.ofNat 64 (q.entries.length-i) ≠ 0#64 := by
    intro h
    have := (eq_word (i:=q.entries.length-i) (j:=0) (by have := slots entry.valid; omega) (by decide)).mp h
    omega
  have g := entry.args.2
  have g1 := entry.header 1568 (by simp)
  have g2 := entry.header 1184 (by simp)
  have count := entry.data.2.2.2.2.2.1
  have now := entry.data.2.2.1
  have ttl := entry.data.2.2.2.1
  simp at g g1 g2 count now ttl
  unfold live at young
  have check : (q.ttl.toNat ≤ (q.now - e.stamp).toNat) := by rw [BitVec.lt_def] at young; omega
  simp [-Nat.not_le] at check
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, entry.branches.hit, logic_e, show Value.trunc .d 1#64 = 1#64 by rfl,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, inv.data, read, left, right, stamp, nz, g, g1, g2, count, now, ttl, length, ageFlag, check]

theorem wrongLength {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    {e : Entry} (inside : e ∈ q.entries) (bound : i < q.entries.length)
    (read : s.mem.readSize .q (record s.regs.rdi q i + 8) = BitVec.ofNat 64 e.length)
    (_stamp : s.mem.readSize .q (record s.regs.rdi q i) = e.stamp)
    (length : e.length ≠ q.count) :
    let path := [7, 8, 9, 10, 11]
    Located rights b t path ∧ Advance b s q (roll t path) i ∧
    eventPath t path = [plain b 33 3,plain b 36 2,⟨b+38,4,some (record s.regs.rdi q i+8,8),none⟩,⟨b+42,4,some (s.regs.rdx+8,8),none⟩,plain b 46 2] := by
  have h := entry.row i bound
  have left := h.1
  have right := h.2.1
  simp at read right
  have nz : BitVec.ofNat 64 (q.entries.length-i) ≠ 0#64 := by
    intro h
    have := (eq_word (i:=q.entries.length-i) (j:=0) (by have := slots entry.valid; omega) (by decide)).mp h
    omega
  have g := entry.args.2
  have g1 := entry.header 1568 (by simp)
  have g2 := entry.header 1184 (by simp)
  have count := entry.data.2.2.2.2.2.1
  have now := entry.data.2.2.1
  have ttl := entry.data.2.2.2.1
  simp at g g1 g2 count now ttl
  have diff : BitVec.ofNat 64 e.length ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := length_bound entry.valid inside; omega)
      (by have := count_bound entry.valid; omega)).mp length
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Advance.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, entry.branches.hit, logic_e, show Value.trunc .d 1#64 = 1#64 by rfl,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, inv.data, read, left, right, nz, g, g1, g2, count, now, ttl, diff]

theorem allEqual {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    (last : j = q.count) :
    let path := [17, 18]
    Located rights b t path ∧ Hit b s (roll t path) ∧
    eventPath t path = [⟨b+69,4,some (s.regs.rdx+8,8),none⟩,plain b 73 2] := by
  have g := entry.args.2
  have count := entry.data.2.2.2.2.2.1
  simp at g count
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Hit.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, entry.branches.hit, logic_e, show Value.trunc .d 1#64 = 1#64 by rfl,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, inv.data, inv.pos, last, g, count]

theorem success {rights : Rights} {b : Word} {s t : Cpu} {q : Request} (entry : Boundary rights b s q) (inv : Hit b s t) :
    Located rights b t [30] ∧ Found b s 1 (roll t [30]) ∧
    eventPath t [30] = [plain b 109 6] := by
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, entry.branches.hit, logic_e, show Value.trunc .d 1#64 = 1#64 by rfl,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack]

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

private theorem innerOffset : 95#64 + innerBack = 69#64 := by decide +kernel
private theorem outerOffset : 104#64 + outerBack = 33#64 := by decide +kernel

private def foldWith (d e : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d e (stepEffectWith d e s i) rest

private theorem fold_eq (t : Cpu) (path : List Nat) : foldWith innerBack outerBack t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

set_option linter.unusedVariables false in
private theorem equalByteWith (d e : Val) (innerOffset : 95#64 + d = 69#64) (outerOffset : 104#64 + e = 33#64) {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 16#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    BytesAt b s q (foldWith d e t [17, 18, 19, 20, 21, 22, 23, 24]) i (j+1) := by
  have g5 := entry.args.2
  have count := entry.data.2.2.2.2.2.1
  simp at g5 count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  simp [proposal,BitVec.add_assoc] at left leftOk
  have rightOk := (entry.row i inside).2.2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at right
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
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, g5, count, inv.data, inv.pos, ne, left, right, leftOk, rightOk, sameByte,proposal,BitVec.ofNat_add, BitVec.add_comm (16#64) (BitVec.ofNat 64 j), widen, innerOffset]

theorem equalByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 16#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x = y) :
    let path := [17, 18, 19, 20, 21, 22, 23, 24]
    let p := (record (s.regs.rdi) q i)
    let l := (proposal (s.regs.rsi) q) + BitVec.ofNat 64 j
    let r := p + 16#64 + BitVec.ofNat 64 j
    Located rights b t path ∧ BytesAt b s q (roll t path) i (j+1) ∧
    eventPath t path = [⟨b+69,4,some (s.regs.rdx+8,8),none⟩,plain b 73 2,⟨b+75,4,some (l,1),none⟩,⟨b+79,6,some (r,1),none⟩,plain b 85 3,plain b 88 2,plain b 90 3,plain b 93 2] := by
  have originalLeft := left
  have originalRight := right
  have g5 := entry.args.2
  have count := entry.data.2.2.2.2.2.1
  simp at g5 count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  simp [proposal,BitVec.add_assoc] at left leftOk
  have rightOk := (entry.row i inside).2.2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at right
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
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, g5, count, inv.data, inv.pos, ne, left, right, leftOk, rightOk, sameByte,proposal,BitVec.ofNat_add, BitVec.add_comm (16#64) (BitVec.ofNat 64 j), widen, innerOffset]

theorem differentByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i j : Nat}
    (entry : Boundary rights b s q) (inv : BytesAt b s q t i j)
    {x y : BitVec 8} (inside : i < q.entries.length) (bound : j < q.count) (small : j < 32)
    (left : s.mem.read ((proposal (s.regs.rsi) q) + BitVec.ofNat 64 j) = x)
    (right : s.mem.read ((record (s.regs.rdi) q i) + 16#64 + BitVec.ofNat 64 j) = y)
    (matchByte : x ≠ y) :
    let path := [17, 18, 19, 20, 21, 22]
    let p := (record (s.regs.rdi) q i)
    let l := (proposal (s.regs.rsi) q) + BitVec.ofNat 64 j
    let r := p + 16#64 + BitVec.ofNat 64 j
    Located rights b t path ∧ Advance b s q (roll t path) i ∧
    eventPath t path = [⟨b+69,4,some (s.regs.rdx+8,8),none⟩,plain b 73 2,⟨b+75,4,some (l,1),none⟩,⟨b+79,6,some (r,1),none⟩,plain b 85 3,plain b 88 2] := by
  have g5 := entry.args.2
  have count := entry.data.2.2.2.2.2.1
  simp at g5 count
  have ne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 q.count :=
    mt (eq_word (by have := count_bound entry.valid; omega)
      (by have := count_bound entry.valid; omega)).mp (by omega)
  have leftOk := entry.input j bound
  simp [proposal,BitVec.add_assoc] at left leftOk
  have rightOk := (entry.row i inside).2.2 j small
  simp at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at rightOk
  rw [BitVec.add_assoc, BitVec.add_comm (16#64)] at right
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
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, g5, count, inv.data, inv.pos, ne, left, right, leftOk, rightOk, sameByte,proposal,BitVec.ofNat_add, BitVec.add_comm (16#64) (BitVec.ofNat 64 j), widen]

private theorem advanceWith (d e : Val) (outerOffset : 104#64 + e = 33#64) {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Advance b s q t i) (inside : i < q.entries.length) :
    Invariant b s q (foldWith d e t [25, 26, 27]) (i+1) := by
  have step : BitVec.ofNat 64 (q.entries.length-i) - 1#64 =
      BitVec.ofNat 64 (q.entries.length-(i+1)) := by
    rw [show q.entries.length-i = q.entries.length-(i+1)+1 by omega,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  constructor <;> simp [foldWith, Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, entry.branches.hit, logic_e, show Value.trunc .d 1#64 = 1#64 by rfl,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, inv.data, step, record_step, outerOffset]

theorem advance {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {i : Nat}
    (entry : Boundary rights b s q) (inv : Advance b s q t i) (inside : i < q.entries.length) :
    let path := [25, 26, 27]
    Located rights b t path ∧ Invariant b s q (roll t path) (i+1) ∧
    eventPath t path = [plain b 95 4,plain b 99 3,plain b 102 2] := by
  have state := advanceWith innerBack outerBack outerOffset entry inv inside
  rw [fold_eq] at state
  dsimp only
  refine ⟨?_,state,?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, offsets, permits, roll, eventPath, observationAt, plain, instructions, sites,
      stepEffectWith, ShellSize.X86_64.multiplied, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, BitVec.truncate_eq_setWidth,
      entry.codeImage, eqFlag, neFlag, entry.branches.absent, entry.branches.finish,
      entry.branches.loop, entry.branches.byte, entry.branches.next, show Value.trunc .d 0#64 = 0#64 by rfl, BitVec.add_assoc, entry.branches.hit, logic_e, show Value.trunc .d 1#64 = 1#64 by rfl,
      inv.pc, inv.live, inv.mem, inv.out, inv.stack, inv.cursor, inv.job, inv.slot, inv.data, record_step, outerOffset]

end Libp2p.Dontwant.X86_64
