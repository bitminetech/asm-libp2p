import Proofs.PromiseKeepX86_64Memory
import Requirements.PromiseKeepX86_64Equal

namespace Libp2p.PromiseKeep.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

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

theorem byteValue (x : UInt8) : Value.zext .b (x.toBitVec.setWidth 64) = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.zext, Value.uval, Value.trunc, Size.mask, BitVec.toNat_and]
  rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

theorem byte_write (x : UInt8) : Value.trunc .d (x.toBitVec.setWidth 64) = x.toBitVec.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp [Value.trunc, Size.mask, BitVec.toNat_and, BitVec.toNat_setWidth]
  have h := x.toBitVec.isLt
  have eq := Nat.and_two_pow_sub_one_eq_mod (x.toBitVec.toNat) 32
  rw [show 2^32 - 1 = 4294967295 by decide, Nat.mod_eq_of_lt (show x.toBitVec.toNat < 2^32 by omega)] at eq
  exact eq

def foldWith (d e : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d e (stepEffectWith d e s i) rest

theorem fold_eq (t : Cpu) (path : List Nat) : foldWith backDelta byteDelta t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

def byteSites (i n : Nat) : List Nat :=
  compareBytes [13, 14]
    (fun _ => [13, 14, 15, 16, 17, 18, 19, 20]) i n

def finishSites (hit : Bool) : List Nat :=
  [21, 22] ++ (if hit then [23] else []) ++ [24, 25, 26]

def visitSites (count : Nat) : Tag → List Nat
  | .vacant => [3, 4, 5, 6, 7] ++ [24, 25, 26]
  | .other => [3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [24, 25, 26]
  | .checked hit => [3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12] ++
      byteSites 0 count ++ finishSites hit

def loopSites (row : Word) (count : Nat) (tags : List Tag) : List Nat :=
  scan [3, 4, 27, 28] (fun _ => visitSites count) row tags

structure Invariant (b : Val) (s t : Cpu) (p : Val) (n : Nat) (q : Request) (m : Mem) (pos : Word) : Prop where
  pc : t.rip = b + pos
  live : t.ms = none
  input : t.regs.rdi = s.regs.rdi
  output : t.regs.rsi = p
  link : t.regs.rsp = s.regs.rsp
  count : t.regs.rcx = BitVec.ofNat 64 n
  none : t.regs.r8 = free
  same : t.mem = m
  len : t.regs.rdx = size q

structure BytesAt (b : Val) (s t : Cpu) (p : Val) (n : Nat) (q : Request) (m : Mem) (e : Entry) (i : Nat) (pos : Word) : Prop where
  pc : t.rip = b + pos
  live : t.ms = none
  input : t.regs.rdi = s.regs.rdi
  output : t.regs.rsi = p
  link : t.regs.rsp = s.regs.rsp
  count : t.regs.rcx = BitVec.ofNat 64 n
  none : t.regs.r8 = free
  same : t.mem = m
  len : t.regs.rdx = size q
  cursor : t.regs.r9 = BitVec.ofNat 64 i
  acc : t.regs.r10 = delta q e i

theorem oneByte {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word} {n : Nat} {e : Entry} {idx i : Nat}
    (entry : Boundary rights b s q) (r : Ready b s q m) (u : Unseen s m idx)
    (atRow : p = record s.regs.rsi idx) (lt : idx < capacity)
    (inv : BytesAt b s t p n q m e i 50) (hi : i < q.count)
    (data : s.mem.read (p + BitVec.ofNat 64 i + 24) = e.data i) :
    let path := [13, 14, 15, 16, 17, 18, 19, 20]
    Located rights b t path ∧ eventPath t path = [plain b 50 3, plain b 53 2, ⟨(b + 55),6,some ((s.regs.rdi + BitVec.ofNat 64 i + 8),1),none⟩, ⟨(b + 61),6,some ((p + BitVec.ofNat 64 i + 24),1),none⟩, plain b 67 3, plain b 70 3, plain b 73 4, plain b 77 2] ∧
    BytesAt b s (roll t path) p n q m e (i+1) 50 := by
  have ne := beforeEnd entry.valid hi
  have l := r.readByte entry i hi
  have d := u.readID entry atRow lt i hi
  have g := entry.readByte i hi
  have h := entry.readID p ⟨idx,lt,atRow⟩ i hi
  have widen (a : Val) : Value.trunc .d (Value.zext .b (m.readSize .b a)) =
      (m.read a).setWidth 64 := by
    have bytes : m.readSize .b a = (m.read a).setWidth 64 := by
      simp [Mem.readSize, Mem.readN, Size.bytes]
    rw [bytes]
    exact (congrArg (Value.trunc .d) (byteValue (UInt8.ofBitVec (m.read a)))).trans (byte_write _)
  have left := l.trans (entry.fields.2 i hi)
  have right := d.trans data
  simp [BitVec.add_assoc] at left right g h
  have adv (d1 d2 : Val) (back : 79#64 + d2 = 50#64) :
      BytesAt b s (foldWith d1 d2 t [13, 14, 15, 16, 17, 18, 19, 20]) p n q m e (i+1) 50 := by
    constructor <;> simp [foldWith, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, inv.cursor, inv.acc,
      ne, g, h, left, right, BitVec.ofNat_add, delta, widen, back]
  have done := adv backDelta byteDelta (by decide +kernel)
  rw [fold_eq] at done
  refine ⟨?_,?_,done⟩
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, inv.cursor, inv.acc,
      ne, g, h, left, right, BitVec.ofNat_add, delta, widen]

theorem compareID {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word} {n : Nat} {e : Entry} {idx i : Nat}
    (entry : Boundary rights b s q) (r : Ready b s q m) (u : Unseen s m idx)
    (atRow : p = record s.regs.rsi idx) (lt : idx < capacity)
    (inv : BytesAt b s t p n q m e i 50)
    (data : ∀ j < q.count, s.mem.read (p + BitVec.ofNat 64 j + 24) = e.data j)
    (left : Nat) (total : i + left = q.count) :
    let path := byteSites i left
    Located rights b t path ∧ eventPath t path = byteTrace b s.regs.rdi p i left ∧
    BytesAt b s (roll t path) p n q m e q.count 79 := by
  induction left generalizing i t with
  | zero =>
    rw [Nat.add_zero] at total
    subst i
    refine ⟨?_,?_,?_⟩
    all_goals try apply BytesAt.mk
    all_goals simp [byteSites, byteTrace, compareBytes, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, inv.cursor, inv.acc, size]
  | succ left ih =>
    have hi : i < q.count := by omega
    obtain ⟨path,trace,nextByte⟩ := oneByte entry r u atRow lt inv hi (data i hi)
    obtain ⟨tail,seen,out⟩ := ih nextByte (by omega)
    change Located rights b t ([13, 14, 15, 16, 17, 18, 19, 20] ++ byteSites (i+1) left) ∧ _
    refine ⟨path.append tail, ?_, ?_⟩
    · change eventPath t ([13, 14, 15, 16, 17, 18, 19, 20] ++ byteSites (i+1) left) = [plain b 50 3, plain b 53 2, ⟨(b + 55),6,some ((s.regs.rdi + BitVec.ofNat 64 i + 8),1),none⟩, ⟨(b + 61),6,some ((p + BitVec.ofNat 64 i + 24),1),none⟩, plain b 67 3, plain b 70 3, plain b 73 4, plain b 77 2] ++ byteTrace b s.regs.rdi p (i+1) left
      rw [eventPath_append, trace, seen]
    · change BytesAt b s (roll t ([13, 14, 15, 16, 17, 18, 19, 20] ++ byteSites (i+1) left)) p n q m e q.count 79
      rw [roll_append]
      exact out

end Libp2p.PromiseKeep.X86_64
