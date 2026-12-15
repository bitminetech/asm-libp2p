import Proofs.PromiseAddARM64Found
import Requirements.PromiseAddARM64Equal

namespace Libp2p.PromiseAdd.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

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

def loopSites : List Bool → List Nat
  | [] => [2,3,26,27]
  | v :: tail => if v then [2,3,4,5,6] ++ foundSites else [2,3,4,5,6,7,8,9] ++ loopSites tail

structure Invariant (b : Word) (s t : State) (p : Word) (n : Nat) : Prop where
  pc : t.pc = b + 8
  live : t.status = .Running
  input : t.readReg64 .x0 = (s.readReg64 .x0)
  output : t.readReg64 .x1 = p
  link : t.readReg64 .lr = s.readReg64 .lr
  count : t.readReg64 .x3 = BitVec.ofNat 64 n
  none : t.readReg64 .x4 = free
  same : t.mem = s.mem

private theorem hit {b : Word} {s t : State} {q : Request} {p peer : Word} {n : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s t p (n+1))
    (bound : n+1 ≤ capacity) (inside : InTable (s.readReg64 .x1) p)
    (value : s.mem.read64 p = peer) (matchPeer : peer = free) :
    let path := [2, 3, 4, 5, 6]
    let u := roll t path
    Located b t path ∧ observePath t path = [((b + 8), []),
      ((b + 12), []),
      ((b + 16), [.read p 8]),
      ((b + 20), []),
      ((b + 24), [])] ∧
    u.pc = b + 40 ∧
    u.status = .Running ∧
    u.readReg64 .x0 = (s.readReg64 .x0) ∧
    u.readReg64 .x1 = p ∧
    u.readReg64 .lr = s.readReg64 .lr ∧
    u.mem = s.mem := by
  have grant := entry.readRow p inside
  have nonzero := remaining bound
  simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same,
      entry.code, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl, BitVec.add_assoc, grant, nonzero, value, matchPeer]

private theorem miss {b : Word} {s t : State} {q : Request} {p peer : Word} {n : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s t p (n+1))
    (bound : n+1 ≤ capacity) (inside : InTable (s.readReg64 .x1) p)
    (value : s.mem.read64 p = peer) (matchPeer : peer ≠ free) :
    let path := [2, 3, 4, 5, 6, 7, 8, 9]
    let u := roll t path
    Located b t path ∧ observePath t path = [((b + 8), []),
      ((b + 12), []),
      ((b + 16), [.read p 8]),
      ((b + 20), []),
      ((b + 24), []),
      ((b + 28), []),
      ((b + 32), []),
      ((b + 36), [])] ∧
    Invariant b s u (p + 56) n := by
  have grant := entry.readRow p inside
  have nonzero := remaining bound
  refine ⟨?_, ?_, ?_⟩
  all_goals try apply Invariant.mk
  all_goals
    simp [Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same,
      entry.code, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl, BitVec.add_assoc, grant, nonzero, value, matchPeer]
  all_goals exact decrease n

theorem scan_table {b : Word} {s t : State} {q : Request} {p : Word}
    (entry : CallBoundary b s q) (peers : List Word) (inv : Invariant b s t p peers.length)
    (idx : Nat) (atRow : p = record (s.readReg64 .x1) idx) (remaining : idx + peers.length = capacity)
    (rows : Table s.mem.read64 p peers) :
    let flags := peers.map (· == free)
    let path := loopSites flags
    let f := roll t path
    Located b t path ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    Ready b s q f.mem ∧ f.mem = (match vacancy p peers with
      | none => s.mem
      | some row => insert Memory.write64 row q s.mem) ∧
    observePath t path = loopTrace b (s.readReg64 .x0) p flags := by
  induction peers generalizing t p idx with
  | nil =>
    have init : Ready b s q s.mem := ⟨entry.code, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
    simp [loopSites, loopTrace, vacancy, scan, Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes,
      inv.pc, inv.count, inv.live, inv.same, inv.link, init, BitVec.add_assoc,
      entry.code, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl]
  | cons peer tail ih =>
    simp only [List.length_cons] at remaining inv
    obtain ⟨value,rest⟩ := rows
    have inside : InTable (s.readReg64 .x1) p := ⟨idx,by omega,atRow⟩
    by_cases matchPeer : peer = free
    · obtain ⟨pre,trace,pc,live,input,output,link,same⟩ :=
        hit entry inv (by omega) inside value matchPeer
      have post := found entry inside pc live input output link same
      obtain ⟨path,done⟩ := post
      simp only [List.map_cons, loopSites, beq_iff_eq, matchPeer, ↓reduceIte, vacancy,
        roll_append, observe_append, trace, loopTrace, scan] at done ⊢
      exact ⟨pre.append path, done.1, done.2.1, done.2.2.1, done.2.2.2.1, by rw [done.2.2.2.2]⟩
    · obtain ⟨pre,trace,after⟩ := miss entry inv (by omega) inside value matchPeer
      have post := ih after (idx+1) (by rw [atRow]; exact next _ _) (by omega) rest
      obtain ⟨path,done⟩ := post
      simp only [List.map_cons, loopSites, beq_iff_eq, matchPeer, ↓reduceIte, vacancy,
        roll_append, observe_append, trace, loopTrace, scan] at done ⊢
      exact ⟨pre.append path, done.1, done.2.1, done.2.2.1, done.2.2.2.1, by rw [done.2.2.2.2]; rfl⟩

end Libp2p.PromiseAdd.ARM64
