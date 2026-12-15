import Proofs.PromiseKeepARM64Visit
import Requirements.PromiseKeepARM64Equal

namespace Libp2p.PromiseKeep.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

theorem visit {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word} {n : Nat} {e : Entry} {idx : Nat}
    (entry : CallBoundary b s q) (r : Ready b s q m) (u : Unseen s m idx)
    (inv : Invariant b s t p (n+1) q m 12) (bound : n+1 ≤ capacity)
    (atRow : p = record (s.readReg64 .x1) idx) (lt : idx < capacity)
    (peer : s.mem.read64 p = e.peer) (length : s.mem.read64 (p+16) = e.length)
    (data : ∀ j < q.count, s.mem.read8 (p + BitVec.ofNat 64 j + 24) = e.data j) :
    let tag := classify q e
    let route := visitSites q.count tag
    let nextMem := if tag = .checked true then Memory.write64 m p free else m
    Located b t route ∧ observePath t route = visitTrace b (s.readReg64 .x0) p q.count tag ∧
    Invariant b s (roll t route) (p+56) n q nextMem 12 := by
  by_cases active : e.peer = free
  · simp only [classify, active, ↓reduceIte]
    exact vacant entry r inv bound u atRow lt peer active
  by_cases len : e.length = size q
  · obtain ⟨pre,seen,bytes⟩ := beginID entry r inv bound u atRow lt peer active length len
    obtain ⟨body,obs,out⟩ := compareID entry r u atRow lt bytes data q.count (Nat.zero_add _)
    have lastPart :
        let hit := sameID q e
        let route := finishSites hit
        Located b (roll (roll t ([3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12])) (byteSites 0 q.count)) route ∧
        observePath (roll (roll t ([3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12])) (byteSites 0 q.count)) route = finishTrace b p hit ∧
        Invariant b s (roll (roll (roll t ([3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12])) (byteSites 0 q.count)) route)
          (p+56) n q (if Tag.checked hit = .checked true then Memory.write64 m p free else m) 12 := by
      dsimp only
      cases test : sameID q e with
      | false =>
        have diff : delta q e q.count ≠ 0#64 := fun h =>
          Bool.false_ne_true (test.symm.trans ((matches_iff q e).mpr h))
        exact different entry r out diff
      | true => exact matched entry r out ⟨idx,lt,atRow⟩ ((matches_iff q e).mp test)
    obtain ⟨finish,seenEnd,done⟩ := lastPart
    simp only [classify, active, len, ↓reduceIte, visitSites, visitTrace]
    refine ⟨?_, ?_, ?_⟩
    · apply Located.append (pre.append body)
      rw [roll_append]
      exact finish
    · rw [observe_append, observe_append, seen, obs, roll_append, seenEnd]
    · rw [roll_append, roll_append]
      exact done
  · simp only [classify, active, len, ↓reduceIte]
    exact other entry r inv bound u atRow lt peer active length len

theorem scan_table {b : Word} {s t : State} {q : Request} {m : Memory} {p : Word}
    (entry : CallBoundary b s q) (rows : List Entry) (r : Ready b s q m)
    (inv : Invariant b s t p rows.length q m 12) (idx : Nat) (u : Unseen s m idx)
    (atRow : p = record (s.readReg64 .x1) idx) (total : idx + rows.length = capacity)
    (contents : Table s.mem.read64 s.mem.read8 q p rows) :
    let tags := rows.map (classify q)
    let route := loopSites p q.count tags
    let f := roll t route
    Located b t route ∧ f.pc = s.readReg64 .lr ∧ f.readReg64 .x0 = 0#64 ∧
    Ready b s q f.mem ∧ f.mem = sweep Memory.write64 q p m rows ∧
    observePath t route = loopTrace b (s.readReg64 .x0) p q.count tags := by
  induction rows generalizing t p idx m with
  | nil =>
    simp [loopSites, loopTrace, sweep, scan, Located, roll, observePath, stepEffect, load, write, instructions, permitted, accesses,
      evalAddrMode, MemWidth.bytes, flags_adv, compare_z, show t.readReg64 .xzr = 0#64 from rfl,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, r]
  | cons e rows ih =>
    simp only [List.length_cons] at total inv
    have lt : idx < capacity := by omega
    obtain ⟨peer,length,data,rest⟩ := contents
    obtain ⟨pre,seen,after⟩ := visit entry r u inv (by omega) atRow lt peer length data
    let m' := if classify q e = .checked true then Memory.write64 m p free else m
    have more : Ready b s q m' ∧ Unseen s m' (idx+1) := by
      unfold m'
      split
      · exact ⟨r.mark entry ⟨idx,lt,atRow⟩,u.mark atRow⟩
      · exact ⟨r,fun a h => u a h.weaken⟩
    have cont := ih more.1 after (idx+1) more.2 (by rw [atRow]; exact next _ _) (by omega) rest
    obtain ⟨pathOK,pc,result,ready,finish,observed⟩ := cont
    simp only [loopSites, loopTrace, List.map_cons, scan, sweep, roll_append, observe_append, seen]
    exact ⟨pre.append pathOK,pc,result,ready,finish,congrArg (List.append _) observed⟩

end Libp2p.PromiseKeep.ARM64
