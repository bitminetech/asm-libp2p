import Proofs.AllocSlotX86_64Memory
import Requirements.AllocSlotX86_64Equal

namespace Libp2p.AllocSlot.X86_64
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

def foldWith (d e : Val) (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => foldWith d e (stepEffectWith d e s i) rest

theorem fold_eq (t : Cpu) (path : List Nat) : foldWith backDelta clearDelta t path = roll t path := by
  induction path generalizing t with
  | nil => rfl
  | cons i rest ih => exact ih _

def clearSites : Nat → List Nat
  | 0 => [18, 19, 20, 21, 25, 26, 27]
  | n+1 => [18, 19, 20, 21, 22, 23] ++ clearSites n

def foundSites (n : Nat) := [14, 15, 16, 17] ++ clearSites n

def loopSites (q : Request) : List Bool → List Nat
  | [] => [3, 4, 24, 25, 26, 27]
  | empty :: tail => [3, 4, 5, 6, 7, 8, 9, 10] ++
      (if empty then foundSites q.payload else [11, 12, 13] ++ loopSites q tail)

structure Finished (b : Word) (s : Cpu) (q : Request) (f : Cpu) (m : Mem) : Prop where
  status : f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧ f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64
  memory : f.mem = m
  ready : Ready b s q f.mem

structure Invariant (b : Word) (s t : Cpu) (off : Word) (n : Nat) (q : Request) : Prop where
  pc : t.rip = b + 11
  live : t.ms = none
  link : t.regs.rsp = s.regs.rsp
  output : t.regs.rdx = s.regs.rdx
  offset : t.regs.rcx = off
  same : t.mem = s.mem
  table : t.regs.rsi = s.regs.rsi
  count : t.regs.r8 = BitVec.ofNat 64 n
  size : t.regs.r9 = BitVec.ofNat 64 (stride q)

structure Cursor (b : Word) (s t : Cpu) (off p : Word) (n : Nat) (m : Mem) : Prop where
  pc : t.rip = b + 66
  live : t.ms = none
  link : t.regs.rsp = s.regs.rsp
  output : t.regs.rdx = s.regs.rdx
  offset : t.regs.rcx = off
  same : t.mem = m
  cursor : t.regs.r10 = p
  left : t.regs.r9 = bytes (n+1)

theorem oneWord {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {off : Word} {m : Mem} {p : Word} {n idx : Nat}
    (entry : Boundary rights b s q) (r : Ready b s q m) (inv : Cursor b s t off p (n+1) m)
    (inside : InTable q off) (atWord : p = s.regs.rsi + off + bytes idx)
    (total : idx + (n+1) = q.payload) :
    let path := [18, 19, 20, 21, 22, 23]
    Located rights b t path ∧ eventPath t path = [plain b 66 4, plain b 70 4, plain b 74 4, plain b 78 2, ⟨(b + 80),7,none,some (p+8,8)⟩, plain b 87 2] ∧
    Cursor b s (roll t path) off (p+8) n (store m (p+8) 0) := by
  have bound := entry.valid.2.2.1
  have nz := bytes_nonzero (n := n) (by omega)
  have w : Writable q s.regs.rsi s.regs.rdx (p+8) :=
    .inr ⟨off,inside,idx+1,by omega,by rw [atWord,BitVec.add_assoc];exact congrArg _ (bytes_next idx)⟩
  have grant := entry.write _ w
  have jump (d1 d2 : Val) (back : 89#64 + d2 = 66#64) :
      Cursor b s (foldWith d1 d2 t [18, 19, 20, 21, 22, 23]) off (p+8) n (store m (p+8) 0) := by
    constructor <;> simp [foldWith, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, entry.branches.loop, entry.branches.found, entry.branches.full, entry.branches.clear, entry.branches.finish, shifted, Regs.get, store, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.cursor,inv.left, r.code, reduceBytes,grant,nz,back]
  have after := jump backDelta clearDelta (by decide +kernel)
  rw [fold_eq] at after
  refine ⟨?_,?_,after⟩
  all_goals simp [Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, entry.branches.loop, entry.branches.found, entry.branches.full, entry.branches.clear, entry.branches.finish, shifted, Regs.get, store, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.cursor,inv.left, r.code, reduceBytes,grant,nz]
  exact ⟨grant,(r.store entry w 0).code⟩

theorem clearPayload {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {off : Word} {m : Mem} {p : Word} {n idx : Nat}
    (entry : Boundary rights b s q) (r : Ready b s q m) (inv : Cursor b s t off p n m)
    (inside : InTable q off) (atWord : p = s.regs.rsi + off + bytes idx)
    (total : idx+n = q.payload) :
    Located rights b t (clearSites n) ∧ eventPath t (clearSites n) = clearTrace b p s.regs.rdx s.regs.rsp n ∧
    Finished b s q (roll t (clearSites n)) (store (clear store p m n) s.regs.rdx off) := by
  induction n generalizing t p m idx with
  | zero =>
    have w : Writable q s.regs.rsi s.regs.rdx s.regs.rdx := .inl rfl
    have grant := entry.write _ w
    have r' := r.store entry w off
    have z : bytes 0 = 0#64 := rfl
    refine ⟨?_,?_,?_⟩
    all_goals try apply Finished.mk
    all_goals simp [clearSites, clearTrace, fill, clear, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, entry.branches.loop, entry.branches.found, entry.branches.full, entry.branches.clear, entry.branches.finish, shifted, Regs.get, store, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.cursor,inv.left, r.code, reduceBytes, entry.readReturn,entry.canonicalRet,r.link, grant, z, r', r'.code, r'.link, store]
  | succ n ih =>
    obtain ⟨here,seen,move⟩ := oneWord entry r inv inside atWord total
    have addr : p+8 = s.regs.rsi + off + bytes (idx+1) := by
      rw [atWord,BitVec.add_assoc,← bytes_next];rfl
    have w : Writable q s.regs.rsi s.regs.rdx (p+8) := .inr ⟨off,inside,idx+1,by omega,addr⟩
    obtain ⟨later,rest,last⟩ := ih (r.store entry w 0) move addr (by omega)
    simp only [clearSites,clearTrace,fill,clear,eventPath_append,roll_append,seen]
    exact ⟨here.append later,congrArg (List.append _) rest,last⟩

end Libp2p.AllocSlot.X86_64
