import Proofs.IdxAddARM64Frame
import Proofs.ShellAddressARM64Steps
import Proofs.PeerReleaseARM64Frame
import Proofs.PeerReleaseReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.PeerRelease.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

theorem touched_owned {s : State} {q : Request} {a : Word} (h : touched s q a) : owned s q a := by
  rcases h with ⟨j, rfl⟩ | h
  · exact .inl ⟨⟨4+j.val,by omega⟩,by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩
  · exact .inr h

theorem inside_cell {s : State} {q : Request} {i : Nat} (hi : i < q.count) (j : Fin 8) :
    touched s q (cell (s.readReg64 .x1) i + BitVec.ofNat 64 j.val) := by
  exact .inr ⟨⟨i*8+j.val, by unfold Request.span; omega⟩, by
    simp [cell, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

structure Ready (base : Word) (s : State) (q : Request) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a n, m.canWrite a n = s.mem.canWrite a n
  outside : ∀ a, ¬touched s q a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

open Libp2p.VarintLength.ARM64 (write8_perm)
theorem Ready.update {base : Word} {s : State} {q : Request} {m n : Memory}
    (r : Ready base s q m) (b : CallBoundary base s q)
    (unchanged : ∀ a, ¬touched s q a → n.cells a = m.cells a)
    (grant : ∀ a k, n.canWrite a k = m.canWrite a k)
    (perm : ∀ a, n.perm a = m.perm a) : Ready base s q n := by
  refine ⟨image_transport r.code ?_, fun a k => (grant a k).trans (r.grants a k),
    fun a h => (unchanged a h).trans (r.outside a h), fun a => (perm a).trans (r.perms a)⟩
  intro j
  exact unchanged _ (fun inside => (b.separate _ (touched_owned inside)).1 ⟨j,rfl⟩)

theorem Ready.state {base : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready base s q m) (b : CallBoundary base s q) :
    Ready base s q (m.write32 (s.readReg64 .x2 + 4) 0) := by
  apply r.update b
  · intro a outside
    exact IdxAdd.ARM64.write32_outside _ _ _ _ (fun i eq => outside (.inl ⟨i,eq⟩))
  · intro a k
    simp only [Memory.canWrite, Memory.write32, write8_allPerm]
  · intro a
    simp only [Memory.write32, write8_perm]

theorem Ready.word {base : Word} {s : State} {q : Request} {m : Memory} {i : Nat}
    (r : Ready base s q m) (b : CallBoundary base s q) (hi : i < q.count) :
    Ready base s q (m.write64 (cell (s.readReg64 .x1) i) 0) := by
  apply r.update b
  · intro a outside
    exact write64_outside _ _ _ _ (fun j eq => outside (eq.symm ▸ inside_cell hi j))
  · intro a k
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]
  · intro a
    simp only [Memory.write64, write8_perm]

def loopSites : Nat → List Nat
  | 0 => [3,4,9,10]
  | n+1 => [3,4,5,6,7,8] ++ loopSites n

structure Invariant (base : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = base + 12
  live : t.status = .Running
  ready : Ready base s q t.mem
  query : t.readReg64 .x1 = cell (s.readReg64 .x1) i
  cursor : t.readReg64 .x2 = displacement i
  length : t.readReg64 .x3 = BitVec.ofNat 64 q.count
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
    (entry : CallBoundary base s q) (inv : Invariant base s q t i)
    (inside : i < q.count) :
    let path := [3,4,5,6,7,8]
    let p := cell (s.readReg64 .x1) i
    Located base t path ∧ Invariant base s q (roll t path) (i+1) ∧
    (roll t path).mem = t.mem.write64 p 0 ∧
    observePath t path = [(base+12, []), (base+16, []), (base+20, [.write p 8]),
      (base+24, []), (base+28, []), (base+32, [])] := by
  have after := inv.ready.word entry inside
  have grant := entry.write i inside
  have ne := displacement_ne entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, extendVal, inv.pc, inv.live, inv.cursor, inv.length, inv.query, cell_next, inv.link,
      flags_adv, compare_z, ne, displacement_next, inv.ready.code, inv.ready.grants, grant,
      after.code, after, BitVec.add_assoc]
  all_goals first | exact after.code | exact after | exact cell_next _ i | exact displacement_next i

theorem clearBody {base : Word} {s t : State} {q : Request} {i n : Nat}
    (entry : CallBoundary base s q) (inv : Invariant base s q t i)
    (left : i + n = q.count) :
    let f := roll t (loopSites n)
    let p := s.readReg64 .x1
    Located base t (loopSites n) ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    Ready base s q f.mem ∧ f.mem = clear Memory.write64 p i t.mem n ∧
    observePath t (loopSites n) = loopTrace base p i n := by
  induction n generalizing i t with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.count := by rw [Nat.add_zero] at left; rw [left]; rfl
    simp [loopSites, loopTrace, Located, roll, observePath, stepEffect, load, write, instructions,
      permitted, accesses, inv.pc, inv.live, inv.cursor, inv.length, inv.link, inv.ready,
      flags_adv, compare_z, eq, inv.ready.code, clear, BitVec.add_assoc]
  | succ n ih =>
    obtain ⟨pre, next, mem, obs⟩ := one entry inv (by omega)
    obtain ⟨post, pc, result, ready, finish, trace⟩ := ih next (by omega)
    dsimp only
    rw [loopSites, roll_append, observe_append, loopTrace, obs, trace]
    refine ⟨pre.append post, pc, result, ready, ?_, rfl⟩
    rw [finish, mem, clear]

end Libp2p.PeerRelease.ARM64
