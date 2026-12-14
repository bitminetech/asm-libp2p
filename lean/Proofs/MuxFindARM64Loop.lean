import Proofs.ShellAddressARM64Steps
import Proofs.MuxFindARM64Frame
import Proofs.MuxFindReference
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.MuxFind.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags compare_carry write8_allPerm write64_outside)
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 6000

structure Ready (base : Word) (s : State) (m : Memory) : Prop where
  code : HasImage base m
  grants : ∀ a n, m.canWrite a n = s.mem.canWrite a n
  outside : ∀ a, ¬Contains (s.readReg64 .x2) 8 a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a

open Libp2p.VarintLength.ARM64 (write8_perm)
theorem Ready.update {base : Word} {s : State} {q : Request} {m n : Memory}
    (r : Ready base s m) (b : CallBoundary base s q)
    (unchanged : ∀ a, ¬Contains (s.readReg64 .x2) 8 a → n.cells a = m.cells a)
    (grant : ∀ a k, n.canWrite a k = m.canWrite a k)
    (perm : ∀ a, n.perm a = m.perm a) : Ready base s n := by
  refine ⟨image_transport r.code ?_, fun a k => (grant a k).trans (r.grants a k),
    fun a h => (unchanged a h).trans (r.outside a h), fun a => (perm a).trans (r.perms a)⟩
  intro j
  exact unchanged _ (fun inside => (b.separate _ inside).1 ⟨j,rfl⟩)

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


def loopSites (q : Request) : List Entry → List Nat :=
  scan 0 q [6,7,19] (fun _ => [6,7,8,9,10,11,12]) (fun _ => [13,14,15,16])
    (fun _ => [17,18])

structure Invariant (b : Word) (s : State) (q : Request) (t : State) (rows : List Entry) : Prop where
  pc : t.pc = b + 24
  live : t.status = .Running
  mem : t.mem = s.mem
  state : t.readReg64 .x0 = s.readReg64 .x0
  out : t.readReg64 .x2 = s.readReg64 .x2
  table : t.readReg64 .x3 = BitVec.ofNat 64 q.table
  cursor : t.readReg64 .x4 = headIndex rows
  id : t.readReg64 .x5 = q.id
  side : t.readReg64 .x6 = q.side
  stride : t.readReg64 .x7 = 368
  none : t.readReg64 .x11 = sentinel
  link : t.readReg64 .lr = s.readReg64 .lr

structure Found (b : Word) (s : State) (value : Word) (t : State) : Prop where
  pc : t.pc = b + 80
  live : t.status = .Running
  mem : t.mem = s.mem
  out : t.readReg64 .x2 = s.readReg64 .x2
  valueAt : t.readReg64 .x8 = value
  link : t.readReg64 .lr = s.readReg64 .lr

private theorem record_eq (state : Word) (q : Request) (e : Entry) :
    state + location q e = record state q e := rfl

private theorem hit {b : Word} {s t : State} {q : Request} {e : Entry} {es : List Entry}
    (entry : CallBoundary b s q) (inv : Invariant b s q t (e :: es))
    (inside : e ∈ q.chain) (data : ChainAt s.mem.read64 (s.readReg64 .x0) q (e :: es))
    (ident : e.id = q.id) (localBit : (e.flags &&& 1#64) = q.side) :
    let path := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
    let p := record (s.readReg64 .x0) q e
    Located b t path ∧ Found b s (location q e) (roll t path) ∧
    observePath t path = [(b+24,[]),(b+28,[]),(b+32,[]),(b+36,[]),(b+40,[.read (p+16) 8]),
      (b+44,[]),(b+48,[]),(b+52,[.read (p+24) 8]),(b+56,[]),(b+60,[]),(b+64,[])] := by
  obtain ⟨id,flags,next,_⟩ := data
  obtain ⟨r1,r2,r3⟩ := entry.row e inside
  simp at r1 r2 r3
  have ne := present entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Found.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, inv.pc, inv.live, inv.mem, inv.state, inv.out, inv.table, inv.cursor, inv.id,
      inv.side, inv.stride, inv.none, inv.link, headIndex, entry.code, flags_adv, compare_z,
      ne, location_eq q e, record_eq, id, flags, next, r1, r2, r3, ident, localBit, BitVec.add_assoc]

private theorem otherSide {b : Word} {s t : State} {q : Request} {e : Entry} {es : List Entry}
    (entry : CallBoundary b s q) (inv : Invariant b s q t (e :: es))
    (inside : e ∈ q.chain) (data : ChainAt s.mem.read64 (s.readReg64 .x0) q (e :: es))
    (ident : e.id = q.id) (localBit : (e.flags &&& 1#64) ≠ q.side) :
    let path := [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18]
    let p := record (s.readReg64 .x0) q e
    Located b t path ∧ Invariant b s q (roll t path) es ∧
    observePath t path = [(b+24,[]),(b+28,[]),(b+32,[]),(b+36,[]),(b+40,[.read (p+16) 8]),
      (b+44,[]),(b+48,[]),(b+52,[.read (p+24) 8]),(b+56,[]),(b+60,[]),(b+64,[]),
      (b+68,[.read (p+112) 8]),(b+72,[])] := by
  obtain ⟨id,flags,next,_⟩ := data
  obtain ⟨r1,r2,r3⟩ := entry.row e inside
  simp at r1 r2 r3
  have ne := present entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, inv.pc, inv.live, inv.mem, inv.state, inv.out, inv.table, inv.cursor, inv.id,
      inv.side, inv.stride, inv.none, inv.link, headIndex, entry.code, flags_adv, compare_z,
      ne, location_eq q e, record_eq, id, flags, next, r1, r2, r3, ident, localBit, BitVec.add_assoc]

private theorem otherID {b : Word} {s t : State} {q : Request} {e : Entry} {es : List Entry}
    (entry : CallBoundary b s q) (inv : Invariant b s q t (e :: es))
    (inside : e ∈ q.chain) (data : ChainAt s.mem.read64 (s.readReg64 .x0) q (e :: es))
    (ident : e.id ≠ q.id) :
    let path := [6, 7, 8, 9, 10, 11, 12, 17, 18]
    let p := record (s.readReg64 .x0) q e
    Located b t path ∧ Invariant b s q (roll t path) es ∧
    observePath t path = [(b+24,[]),(b+28,[]),(b+32,[]),(b+36,[]),(b+40,[.read (p+16) 8]),
      (b+44,[]),(b+48,[]),
      (b+68,[.read (p+112) 8]),(b+72,[])] := by
  obtain ⟨id,flags,next,_⟩ := data
  obtain ⟨r1,r2,r3⟩ := entry.row e inside
  simp at r1 r2 r3
  have ne := present entry.valid inside
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, inv.pc, inv.live, inv.mem, inv.state, inv.out, inv.table, inv.cursor, inv.id,
      inv.side, inv.stride, inv.none, inv.link, headIndex, entry.code, flags_adv, compare_z,
      ne, location_eq q e, record_eq, id, flags, next, r1, r2, r3, ident, BitVec.add_assoc]

theorem traverse {b : Word} {s t : State} {q : Request} {rows : List Entry}
    (entry : CallBoundary b s q) (inv : Invariant b s q t rows)
    (sub : ∀ e ∈ rows, e ∈ q.chain) (data : ChainAt s.mem.read64 (s.readReg64 .x0) q rows) :
    Located b t (loopSites q rows) ∧ Found b s (lookup q rows) (roll t (loopSites q rows)) ∧
    observePath t (loopSites q rows) = loopTrace b (s.readReg64 .x0) q rows := by
  induction rows generalizing t with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    all_goals try apply Found.mk
    all_goals simp [loopSites, loopTrace, scan, lookup_nil, Located, roll, observePath,
      stepEffect, load, write, instructions, permitted, accesses, inv.pc, inv.live, inv.mem,
      inv.out, inv.cursor, inv.none, inv.link, headIndex, entry.code, flags_adv, compare_z, BitVec.add_assoc]
  | cons e es ih =>
    have inside := sub e List.mem_cons_self
    have tail {u : State} (h : Invariant b s q u es) := ih h (fun a ha => sub a (.tail _ ha)) data.2.2.2
    by_cases ident : e.id = q.id
    · by_cases bit : (e.flags &&& 1#64) = q.side
      · simpa only [loopSites,loopTrace,scan,lookup_cons,qualifies,ident,bit,beq_self_eq_true,
          Bool.and_self,if_true,List.append_nil,List.cons_append,List.nil_append]
          using hit entry inv inside data ident bit
      · obtain ⟨start,next,events⟩ := otherSide entry inv inside data ident bit
        obtain ⟨rest,found,obs⟩ := tail next
        have trace := observe_append t [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] (loopSites q es)
        rw [events,obs] at trace
        have final := start.append rest
        simpa [loopSites,loopTrace,scan,lookup_cons,qualifies,ident,bit,roll] using And.intro final (And.intro found trace)
    · obtain ⟨start,next,events⟩ := otherID entry inv inside data ident
      obtain ⟨rest,found,obs⟩ := tail next
      have trace := observe_append t [6, 7, 8, 9, 10, 11, 12, 17, 18] (loopSites q es)
      rw [events,obs] at trace
      have final := start.append rest
      simpa [loopSites,loopTrace,scan,lookup_cons,qualifies,ident,roll] using And.intro final (And.intro found trace)

end Libp2p.MuxFind.ARM64
