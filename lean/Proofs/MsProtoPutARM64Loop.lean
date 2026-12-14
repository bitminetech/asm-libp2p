import Proofs.ShellAddressARM64Steps
import Proofs.MsProtoPutARM64Frame
import Proofs.MsProtoPutReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.MsProtoPut.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

theorem input_inside {q : Request} {i : Nat} (r : Word) (hi : i < q.count) :
    Contains r q.span (source r q + displacement i) :=
  ⟨⟨q.offset + i, by unfold Request.span; omega⟩, by
    simp only [source, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem output_inside {q : Request} {i : Nat} (dst : Word) (v : Valid q) (hi : i < q.count) :
    Contains dst 144 (dest dst q + displacement i) := by
  have cap := (bounds v).2
  unfold Request.total Request.length at cap
  exact ⟨⟨8 + q.width + i, by omega⟩, by
    simp only [dest, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem newline_inside {q : Request} {i : Nat} (dst : Word) (v : Valid q) (hi : i = q.count) :
    Contains dst 144 (dest dst q + displacement i) := by
  have cap := (bounds v).2
  unfold Request.total Request.length at cap
  exact ⟨⟨8 + q.width + i, by omega⟩, by
    simp only [dest, displacement, BitVec.ofNat_add, BitVec.add_assoc]⟩

structure Ready (base : Word) (s : State) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a n, m.canWrite a n = s.mem.canWrite a n
  outside : ∀ a, ¬Contains (s.readReg64 .x2) 144 a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

open Libp2p.VarintLength.ARM64 (write8_perm)
theorem Ready.update {base : Word} {s : State} {q : Request} {m n : Memory}
    (r : Ready base s m) (b : CallBoundary base s q)
    (unchanged : ∀ a, ¬Contains (s.readReg64 .x2) 144 a → n.cells a = m.cells a)
    (grant : ∀ a k, n.canWrite a k = m.canWrite a k)
    (perm : ∀ a, n.perm a = m.perm a) : Ready base s n := by
  refine ⟨image_transport r.code ?_, fun a k => (grant a k).trans (r.grants a k),
    fun a h => (unchanged a h).trans (r.outside a h), fun a => (perm a).trans (r.perms a)⟩
  intro j
  exact unchanged _ (fun inside => (b.separate _ inside).1 ⟨j,rfl⟩)

theorem Ready.byte {base : Word} {s : State} {q : Request} {m : Memory} {p : Word}
    (r : Ready base s m) (b : CallBoundary base s q)
    (target : Contains (s.readReg64 .x2) 144 p) (v : BitVec 8) : Ready base s (m.write8 p v) := by
  apply r.update b
  · intro a outside
    have neq : a ≠ p := fun e => outside (e.symm ▸ target)
    simp [Memory.write8, neq]
  · intro a k
    simp only [Memory.canWrite, write8_allPerm]
  · exact fun _ => write8_perm _ _ _ _

theorem Ready.size {base : Word} {s : State} {q : Request} {m : Memory}
    (r : Ready base s m) (b : CallBoundary base s q) (v : Word) :
    Ready base s (m.write64 (s.readReg64 .x2) v) := by
  apply r.update b
  · intro a outside
    exact write64_outside _ _ _ _ (fun i eq => outside ⟨⟨i.val,by omega⟩,eq⟩)
  · intro a k
    simp only [Memory.canWrite, Memory.write64, write8_allPerm]
  · intro a
    simp only [Memory.write64, write8_perm]

theorem Ready.body {base : Word} {s : State} {q : Request} {m : Memory} {i : Nat}
    (r : Ready base s m) (b : CallBoundary base s q) (inside : i < q.count) :
    let a := source (s.readReg64 .x1) q + displacement i
    m.read8 a = q.payload i ∧ m.canRead a 1 = true := by
  let a := source (s.readReg64 .x1) q + displacement i
  have same : m.cells a = s.mem.cells a :=
    r.outside a (fun h => (b.separate _ h).2.1 (input_inside _ inside))
  have data : s.mem.read8 a = q.payload i := b.data i inside
  have grant : s.mem.canRead a 1 = true := b.readBody i inside
  change m.read8 a = _ ∧ m.canRead a 1 = _
  simpa [Memory.read8, Memory.canRead, Memory.allPerm, Memory.allNoLazyFree,
    Memory.isLazyFree, Memory.perm, Memory.rawPerm, same] using And.intro data grant

def loopSites : Nat → List Nat
  | 0 => [15,16,21,22,23,24]
  | n+1 => [15,16,17,18,19,20] ++ loopSites n

structure Invariant (base : Word) (s : State) (q : Request) (t : State) (i : Nat) : Prop where
  pc : t.pc = base + 60
  live : t.status = .Running
  ready : Ready base s t.mem
  query : t.readReg64 .x1 = source (s.readReg64 .x1) q
  cursor : t.readReg64 .x2 = displacement i
  address : t.readReg64 .x5 = dest (s.readReg64 .x2) q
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
    let path := [15,16,17,18,19,20]
    let p := dest (s.readReg64 .x2) q + displacement i
    Located base t path ∧ Invariant base s q (roll t path) (i+1) ∧
    (roll t path).mem = t.mem.write8 p (q.payload i) ∧
    observePath t path = [(base+60, []), (base+64, []), (base+68, [.read (source (s.readReg64 .x1) q + displacement i) 1]),
      (base+72, [.write p 1]),
      (base+76, []), (base+80, [])] := by
  have target := output_inside (s.readReg64 .x2) entry.valid inside
  have after := inv.ready.byte entry target (q.payload i)
  obtain ⟨payload, canRead⟩ := inv.ready.body entry inside
  have grant := entry.write _ target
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
    (entry : CallBoundary base s q) (inv : Invariant base s q t i)
    (left : i + n = q.count) :
    let f := roll t (loopSites n)
    let p := dest (s.readReg64 .x2) q
    Located base t (loopSites n) ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    Ready base s f.mem ∧ f.mem = fill q Memory.write8 p i t.mem n ∧
    observePath t (loopSites n) = loopTrace base (source (s.readReg64 .x1) q) p i n := by
  induction n generalizing i t with
  | zero =>
    have eq : displacement i = BitVec.ofNat 64 q.count := by rw [Nat.add_zero] at left; rw [left]; rfl
    have hit := newline_inside (s.readReg64 .x2) entry.valid (by omega : i = q.count)
    have after := inv.ready.byte entry hit 10
    have grant := entry.write _ hit
    rw [eq] at after grant
    simp [loopSites, loopTrace, Located, roll, observePath, stepEffect, load, write, instructions,
      permitted, accesses, inv.pc, inv.live, inv.cursor, inv.length, inv.link, inv.ready,
      flags_adv, compare_z, eq, inv.ready.code, fill, BitVec.add_assoc,
      inv.address, inv.ready.grants, grant, after.code, after, evalAddrMode, extendVal]
    all_goals repeat' first | apply And.intro | exact after.code | exact after | exact grant
  | succ n ih =>
    obtain ⟨pre, next, mem, obs⟩ := one entry inv (by omega)
    obtain ⟨post, pc, result, ready, finish, trace⟩ := ih next (by omega)
    dsimp only
    rw [loopSites, roll_append, observe_append, loopTrace, obs, trace]
    refine ⟨pre.append post, pc, result, ready, ?_, rfl⟩
    rw [finish, mem, fill]

end Libp2p.MsProtoPut.ARM64
