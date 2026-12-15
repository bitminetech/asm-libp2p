import Proofs.AllocSlotARM64Memory
import Requirements.AllocSlotARM64Equal

namespace Libp2p.AllocSlot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
  have result : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
    simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]
    change 1#64 + (~~~b + a) = _
    rw [← BitVec.add_assoc, BitVec.add_comm (1#64) (~~~b), ← BitVec.neg_eq_not_add,
      BitVec.add_comm, ← BitVec.sub_eq_add_neg]
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [result]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_iff_eq_add, BitVec.zero_add]



theorem flags_adv (s : State) (f : PState) : (s.setPState f).advancePC.pstate = f := rfl

def clearSites : Nat → List Nat
  | 0 => [17, 18, 19, 20, 24, 25, 26]
  | n+1 => [17, 18, 19, 20, 21, 22] ++ clearSites n

def foundSites (n : Nat) := [13, 14, 15, 16] ++ clearSites n

def loopSites (q : Request) : List Bool → List Nat
  | [] => [3, 4, 23, 24, 25, 26]
  | empty :: tail => [3, 4, 5, 6, 7, 8, 9] ++
      (if empty then foundSites q.payload else [10, 11, 12] ++ loopSites q tail)

structure Finished (b : Word) (s : State) (q : Request) (f : State) (m : Memory) : Prop where
  status : f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64
  memory : f.mem = m
  ready : Ready b s q f.mem

structure Invariant (b : Word) (s t : State) (off : Word) (n : Nat) (q : Request) : Prop where
  pc : t.pc = b + 12
  live : t.status = .Running
  link : t.readReg64 .lr = s.readReg64 .lr
  output : t.readReg64 .x2 = (s.readReg64 .x2)
  offset : t.readReg64 .x3 = off
  same : t.mem = s.mem
  table : t.readReg64 .x1 = (s.readReg64 .x1)
  count : t.readReg64 .x4 = BitVec.ofNat 64 n
  size : t.readReg64 .x5 = BitVec.ofNat 64 (stride q)

structure Cursor (b : Word) (s t : State) (off p : Word) (n : Nat) (m : Memory) : Prop where
  pc : t.pc = b + 68
  live : t.status = .Running
  link : t.readReg64 .lr = s.readReg64 .lr
  output : t.readReg64 .x2 = (s.readReg64 .x2)
  offset : t.readReg64 .x3 = off
  same : t.mem = m
  cursor : t.readReg64 .x6 = p
  left : t.readReg64 .x5 = bytes (n+1)

theorem oneWord {b : Word} {s t : State} {q : Request} {off : Word} {m : Memory} {p : Word} {n idx : Nat}
    (entry : CallBoundary b s q) (r : Ready b s q m) (inv : Cursor b s t off p (n+1) m)
    (inside : InTable q off) (atWord : p = (s.readReg64 .x1) + off + bytes idx)
    (total : idx + (n+1) = q.payload) :
    let path := [17, 18, 19, 20, 21, 22]
    Located b t path ∧ observePath t path = [((b + 68), []), ((b + 72), []), ((b + 76), []), ((b + 80), []), ((b + 84), [.write (p+8) 8]), ((b + 88), [])] ∧
    Cursor b s (roll t path) off (p+8) n (Memory.write64 m (p+8) 0) := by
  have bound := entry.valid.2.2.1
  have nz := bytes_nonzero (n := n) (by omega)
  have w : Writable q (s.readReg64 .x1) (s.readReg64 .x2) (p+8) :=
    .inr ⟨off,inside,idx+1,by omega,by rw [atWord,BitVec.add_assoc];exact congrArg _ (bytes_next idx)⟩
  have grant := (r.grants _ 8).trans (entry.write _ w)
  refine ⟨?_,?_,?_⟩
  all_goals try apply Cursor.mk
  all_goals simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.cursor,inv.left, r.code, reduceBytes,grant,nz]
  exact ⟨grant,(r.store entry w 0).code⟩

theorem clearPayload {b : Word} {s t : State} {q : Request} {off : Word} {m : Memory} {p : Word} {n idx : Nat}
    (entry : CallBoundary b s q) (r : Ready b s q m) (inv : Cursor b s t off p n m)
    (inside : InTable q off) (atWord : p = (s.readReg64 .x1) + off + bytes idx)
    (total : idx+n = q.payload) :
    Located b t (clearSites n) ∧ observePath t (clearSites n) = clearTrace b p (s.readReg64 .x2) n ∧
    Finished b s q (roll t (clearSites n)) (Memory.write64 (clear Memory.write64 p m n) (s.readReg64 .x2) off) := by
  induction n generalizing t p m idx with
  | zero =>
    have w : Writable q (s.readReg64 .x1) (s.readReg64 .x2) (s.readReg64 .x2) := .inl rfl
    have grant := (r.grants _ 8).trans (entry.write _ w)
    have r' := r.store entry w off
    have z : bytes 0 = 0#64 := rfl
    refine ⟨?_,?_,?_⟩
    all_goals try apply Finished.mk
    all_goals simp [clearSites, clearTrace, fill, clear, Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl, inv.pc,inv.live,inv.link,inv.output,inv.offset,inv.same,BitVec.add_assoc, inv.cursor,inv.left, r.code, reduceBytes, r.code, grant, z, r', r'.code, grant, r.code]
  | succ n ih =>
    obtain ⟨here,seen,move⟩ := oneWord entry r inv inside atWord total
    have addr : p+8 = (s.readReg64 .x1) + off + bytes (idx+1) := by
      rw [atWord,BitVec.add_assoc,← bytes_next];rfl
    have w : Writable q (s.readReg64 .x1) (s.readReg64 .x2) (p+8) := .inr ⟨off,inside,idx+1,by omega,addr⟩
    obtain ⟨later,rest,last⟩ := ih (r.store entry w 0) move addr (by omega)
    simp only [clearSites,clearTrace,fill,clear,observe_append,roll_append,seen]
    exact ⟨here.append later,congrArg (List.append _) rest,last⟩

end Libp2p.AllocSlot.ARM64
