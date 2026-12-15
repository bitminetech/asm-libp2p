import Proofs.PromiseKeepX86_64Visit
import Requirements.PromiseKeepX86_64Equal

namespace Libp2p.PromiseKeep.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false

theorem visit {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word} {n : Nat} {e : Entry} {idx : Nat}
    (entry : Boundary rights b s q) (r : Ready b s q m) (u : Unseen s m idx)
    (inv : Invariant b s t p (n+1) q m 15) (bound : n+1 ≤ capacity)
    (atRow : p = record s.regs.rsi idx) (lt : idx < capacity)
    (peer : (s.mem.readSize .q) p = e.peer) (length : (s.mem.readSize .q) (p+16) = e.length)
    (data : ∀ j < q.count, s.mem.read (p + BitVec.ofNat 64 j + 24) = e.data j) :
    let tag := classify q e
    let route := visitSites q.count tag
    let nextMem := if tag = .checked true then store m p free else m
    Located rights b t route ∧ eventPath t route = visitTrace b s.regs.rdi p q.count tag ∧
    Invariant b s (roll t route) (p+56) n q nextMem 15 := by
  by_cases active : e.peer = free
  · simp only [classify, active, ↓reduceIte]
    exact vacant entry r inv bound u atRow lt peer active
  by_cases len : e.length = size q
  · obtain ⟨pre,seen,bytes⟩ := beginID entry r inv bound u atRow lt peer active length len
    obtain ⟨body,obs,out⟩ := compareID entry r u atRow lt bytes data q.count (Nat.zero_add _)
    have lastPart :
        let hit := sameID q e
        let route := finishSites hit
        Located rights b (roll (roll t ([3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12])) (byteSites 0 q.count)) route ∧
        eventPath (roll (roll t ([3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12])) (byteSites 0 q.count)) route = finishTrace b p hit ∧
        Invariant b s (roll (roll (roll t ([3, 4, 5, 6, 7] ++ [8, 9, 10] ++ [11, 12])) (byteSites 0 q.count)) route)
          (p+56) n q (if Tag.checked hit = .checked true then store m p free else m) 15 := by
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
    · rw [eventPath_append, eventPath_append, seen, obs, roll_append, seenEnd]
    · rw [roll_append, roll_append]
      exact done
  · simp only [classify, active, len, ↓reduceIte]
    exact other entry r inv bound u atRow lt peer active length len

theorem scan_table {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {m : Mem} {p : Word}
    (entry : Boundary rights b s q) (rows : List Entry) (r : Ready b s q m)
    (inv : Invariant b s t p rows.length q m 15) (idx : Nat) (u : Unseen s m idx)
    (atRow : p = record s.regs.rsi idx) (total : idx + rows.length = capacity)
    (contents : Table (s.mem.readSize .q) s.mem.read q p rows) :
    let tags := rows.map (classify q)
    let route := loopSites p q.count tags
    let f := roll t route
    Located rights b t route ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧ f.ms = none ∧ f.regs.rsp = s.regs.rsp + 8#64 ∧
    Ready b s q f.mem ∧ f.mem = sweep store q p m rows ∧
    eventPath t route = loopTrace b s.regs.rdi p s.regs.rsp q.count tags := by
  induction rows generalizing t p idx m with
  | nil =>
    simp [loopSites, loopTrace, sweep, scan, Located, roll, eventPath, offsets, permits, observationAt, plain, instructions, sites,
      stepEffectWith, load, cmp, branch, logic, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set,
      Value.writeView, BitVec.truncate_eq_setWidth, Cpu.undefBit, zero, widened,
      show Value.trunc .d 0#64 = 0#64 from by decide, eqFlag, neFlag, entry.branches.loop,
      entry.branches.finishBytes, entry.branches.bytes, entry.branches.advance, entry.branches.finish,
      inv.pc, inv.live, inv.input, inv.output, inv.link, inv.count, inv.none, inv.same, inv.len,
      r.code, BitVec.add_assoc, r.link, entry.readReturn, entry.canonicalRet, r]
  | cons e rows ih =>
    simp only [List.length_cons] at total inv
    have lt : idx < capacity := by omega
    obtain ⟨peer,length,data,rest⟩ := contents
    obtain ⟨pre,seen,after⟩ := visit entry r u inv (by omega) atRow lt peer length data
    let m' := if classify q e = .checked true then store m p free else m
    have more : Ready b s q m' ∧ Unseen s m' (idx+1) := by
      unfold m'
      split
      · exact ⟨r.mark entry ⟨idx,lt,atRow⟩,u.mark atRow⟩
      · exact ⟨r,fun a h => u a h.weaken⟩
    have cont := ih more.1 after (idx+1) more.2 (by rw [atRow]; exact next _ _) (by omega) rest
    obtain ⟨pathOK,pc,result,live,sp,ready,finish,observed⟩ := cont
    simp only [loopSites, loopTrace, List.map_cons, scan, sweep, roll_append, eventPath_append, seen]
    exact ⟨pre.append pathOK,pc,result,live,sp,ready,finish,congrArg (List.append _) observed⟩

end Libp2p.PromiseKeep.X86_64
