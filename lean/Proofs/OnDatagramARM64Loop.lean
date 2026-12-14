import Proofs.ShellAddressARM64Steps
import Proofs.OnDatagramARM64Frame
import Proofs.OnDatagramReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.OnDatagram.ARM64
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

private theorem query_apart {base : Word} {s : State} {q : Request} {p : Word}
    (entry : CallBoundary base s q) (ok : Fits q) (target : Target (s.readReg64 .x0) q p)
    {i : Nat} (hi : i < q.words) (j k : Fin 8) :
    s.readReg64 .x1 + displacement i + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val := by
  intro eq
  apply (entry.separate _ (target_inside entry.valid ok target k)).2.1
  refine ⟨⟨16 + i * 8 + j.val, by have := body_inside hi; omega⟩, ?_⟩
  simpa only [displacement, BitVec.ofNat_add, BitVec.add_assoc] using eq.symm

structure Ready (base : Word) (s : State) (q : Request) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a, m.canWrite a 8 = s.mem.canWrite a 8
  body : ∀ i, i < q.words →
    m.read64 (s.readReg64 .x1 + displacement i) = q.payload i ∧
    m.canRead (s.readReg64 .x1 + displacement i) 8 = true

theorem Ready.store {base : Word} {s : State} {q : Request} {m : Memory} {p : Word}
    (ready : Ready base s q m) (entry : CallBoundary base s q) (ok : Fits q)
    (target : Target (s.readReg64 .x0) q p) (v : Word) : Ready base s q (m.write64 p v) := by
  constructor
  · apply image_transport ready.code
    intro j
    apply write64_outside
    intro k eq
    exact (entry.separate _ (target_inside entry.valid ok target k)).1 ⟨j,eq.symm⟩
  · intro a
    rw [← ready.grants]
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]

  · intro i hi
    let a := s.readReg64 .x1 + displacement i
    have cell (j : Fin 8) := write64_outside m p (a + BitVec.ofNat 64 j.val) v (query_apart entry ok target hi j)
    have h0 : (m.write64 p v).cells (a + 0#64) = m.cells (a + 0#64) := cell 0
    have h1 : (m.write64 p v).cells (a + 1#64) = m.cells (a + 1#64) := cell 1
    have h2 : (m.write64 p v).cells (a + 2#64) = m.cells (a + 2#64) := cell 2
    have h3 : (m.write64 p v).cells (a + 3#64) = m.cells (a + 3#64) := cell 3
    have h4 : (m.write64 p v).cells (a + 4#64) = m.cells (a + 4#64) := cell 4
    have h5 : (m.write64 p v).cells (a + 5#64) = m.cells (a + 5#64) := cell 5
    have h6 : (m.write64 p v).cells (a + 6#64) = m.cells (a + 6#64) := cell 6
    have h7 : (m.write64 p v).cells (a + 7#64) = m.cells (a + 7#64) := cell 7
    simp only [BitVec.add_zero] at h0
    have before : m.read64 a = q.payload i ∧ m.canRead a 8 = true := ready.body i hi
    change (m.write64 p v).read64 a = _ ∧ (m.write64 p v).canRead a 8 = _
    simpa [Memory.read64, Memory.read8, Memory.canRead, Memory.allPerm, Memory.allNoLazyFree,
      Memory.perm, Memory.isLazyFree, BitVec.add_assoc, h0,h1,h2,h3,h4,h5,h6,h7] using before

def loopSites : Nat → List Nat
  | 0 => [15,16,21,22]
  | n+1 => [15,16,17,18,19,20] ++ loopSites n

structure Invariant (base : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = base + 60
  live : t.status = .Running
  ready : Ready base s q t.mem
  query : t.readReg64 .x1 = s.readReg64 .x1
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
    let path := [15,16,17,18,19,20]
    let p := dest (s.readReg64 .x0) q + displacement i
    Located base t path ∧ Invariant base s q (roll t path) (i+1) ∧
    (roll t path).mem = t.mem.write64 p (q.payload i) ∧
    observePath t path = [(base+60, []), (base+64, []), (base+68, [.read (s.readReg64 .x1 + displacement i) 8]),
      (base+72, [.write p 8]),
      (base+76, []), (base+80, [])] := by
  have after := inv.ready.store entry ok (.body i inside) (q.payload i)
  obtain ⟨payload, canRead⟩ := inv.ready.body i inside
  have grant := entry.write ok _ (.body i inside)
  have ne := displacement_ne entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, extendVal, inv.pc, inv.live, inv.cursor, inv.length, inv.query, payload, canRead, inv.address, inv.link,
      flags_adv, compare_z, ne, displacement_next, inv.ready.code, inv.ready.grants, grant,
      after.code, after, BitVec.add_assoc]
  all_goals first | exact after.code | exact after | exact displacement_next i

theorem copyBody {base : Word} {s t : State} {q : Request} {i n : Nat}
    (entry : CallBoundary base s q) (ok : Fits q) (inv : Invariant base s q t i)
    (left : i + n = q.words) :
    let f := roll t (loopSites n)
    let p := dest (s.readReg64 .x0) q
    Located base t (loopSites n) ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    f.mem = fill q Memory.write64 p i t.mem n ∧
    observePath t (loopSites n) = loopTrace base (s.readReg64 .x1) p i n := by
  induction n generalizing i t with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.length := by rw [Nat.add_zero] at left; rw [left]; rfl
    simp [loopSites, loopTrace, Located, roll, observePath, stepEffect, load, write, instructions,
      permitted, accesses, inv.pc, inv.live, inv.cursor, inv.length, inv.link,
      flags_adv, compare_z, eq, inv.ready.code, fill, BitVec.add_assoc]
  | succ n ih =>
    obtain ⟨pre, next, mem, obs⟩ := one entry ok inv (by omega)
    obtain ⟨post, pc, result, finish, trace⟩ := ih next (by omega)
    dsimp only
    rw [loopSites, roll_append, observe_append, loopTrace, obs, trace, finish, mem, fill]
    exact ⟨pre.append post, pc, result, rfl, rfl⟩

end Libp2p.OnDatagram.ARM64
