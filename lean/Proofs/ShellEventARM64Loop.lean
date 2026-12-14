import Proofs.ShellAddressARM64Steps
import Proofs.ShellEventARM64Frame
import Proofs.ShellEventReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ShellEvent.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

theorem target_inside {q : Request} {s p : Word} (valid : Valid q) (ok : Fits q)
    (target : Target s q p) (j : Fin 8) :
    Contains s q.extent (p + BitVec.ofNat 64 j.val) := by
  obtain ⟨off,h,rfl⟩ := bounded valid ok target
  exact ⟨⟨off + j.val, by omega⟩, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

structure Ready (base : Word) (s : State) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a, m.canWrite a 8 = s.mem.canWrite a 8

theorem Ready.store {base : Word} {s : State} {q : Request} {m : Memory} {p : Word}
    (ready : Ready base s m) (entry : CallBoundary base s q) (ok : Fits q)
    (target : Target (s.readReg64 .x0) q p) (v : Word) : Ready base s (m.write64 p v) := by
  constructor
  · apply image_transport ready.code
    intro j
    apply write64_outside
    intro k eq
    exact (entry.separate _ (target_inside entry.valid ok target k)).1 ⟨j,eq.symm⟩
  · intro a
    rw [← ready.grants]
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]

def loopSites : Nat → List Nat
  | 0 => [15,16,20,21]
  | n+1 => [15,16,17,18,19] ++ loopSites n

structure Invariant (base : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = base + 60
  live : t.status = .Running
  ready : Ready base s t.mem
  cursor : t.readReg64 .x2 = displacement i
  address : t.readReg64 .x3 = dest (s.readReg64 .x0) q
  length : t.readReg64 .x5 = BitVec.ofNat 64 q.length
  link : t.readReg64 .lr = s.readReg64 .lr

private theorem compare_z (a b : BitVec 64) : (compareFlags a b).z = (a == b) := by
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

private theorem one {base : Word} {s t : State} {q : Request} {i : Nat}
    (entry : CallBoundary base s q) (ok : Fits q) (inv : Invariant base s q t i)
    (inside : i < q.words) :
    let path := [15,16,17,18,19]
    let p := dest (s.readReg64 .x0) q + displacement i
    Located base t path ∧ Invariant base s q (roll t path) (i+1) ∧
    (roll t path).mem = t.mem.write64 p 0 ∧
    observePath t path = [(base+60, []), (base+64, []), (base+68, [.write p 8]),
      (base+72, []), (base+76, [])] := by
  have after := inv.ready.store entry ok (.body i inside) 0
  have grant := entry.write ok _ (.body i inside)
  have ne := displacement_ne entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, write, instructions, permitted, accesses,
      evalAddrMode, extendVal, inv.pc, inv.live, inv.cursor, inv.length, inv.address, inv.link,
      flags_adv, compare_z, ne, displacement_next, inv.ready.code, inv.ready.grants, grant,
      after.code, after, BitVec.add_assoc]
  all_goals first | exact after.code | exact after | exact displacement_next i

theorem clear {base : Word} {s t : State} {q : Request} {i n : Nat}
    (entry : CallBoundary base s q) (ok : Fits q) (inv : Invariant base s q t i)
    (left : i + n = q.words) :
    let f := roll t (loopSites n)
    let p := dest (s.readReg64 .x0) q
    Located base t (loopSites n) ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = fill Memory.write64 p i t.mem n ∧
    observePath t (loopSites n) = loopTrace base p i n := by
  induction n generalizing i t with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.length := by rw [Nat.add_zero] at left; rw [left]; rfl
    simp [loopSites, loopTrace, Located, roll, observePath, stepEffect, write, instructions,
      permitted, accesses, inv.pc, inv.live, inv.cursor, inv.length, inv.link,
      flags_adv, compare_z, eq, inv.ready.code, fill, BitVec.add_assoc]
  | succ n ih =>
    obtain ⟨pre, next, mem, obs⟩ := one entry ok inv (by omega)
    obtain ⟨post, pc, result, finish, trace⟩ := ih next (by omega)
    dsimp only
    rw [loopSites, roll_append, observe_append, loopTrace, obs, trace, finish, mem, fill]
    exact ⟨pre.append post, pc, result, rfl, rfl⟩

end Libp2p.ShellEvent.ARM64
