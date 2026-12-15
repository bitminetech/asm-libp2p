import Proofs.AllocSlotARM64Visit
import Requirements.AllocSlotARM64Equal

namespace Libp2p.AllocSlot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (compareFlags)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false


theorem scan_table {b : Word} {s t : State} {q : Request} {off : Word}
    (entry : CallBoundary b s q) (rows : List Word) (inv : Invariant b s t off rows.length q)
    (idx : Nat) (atRow : off = atIndex q idx) (total : idx + rows.length = q.heads.length)
    (contents : Table s.mem.read64 (s.readReg64 .x1) q off rows) :
    let flags := rows.map vacant
    let route := loopSites q flags
    let result := match vacancy q off rows with
      | none => Memory.write64 s.mem (s.readReg64 .x2) 0
      | some (key,h) => allocate Memory.write64 (s.readReg64 .x1) (s.readReg64 .x2) q s.mem key h
    Located b t route ∧ observePath t route = loopTrace b ((s.readReg64 .x1) + off) (s.readReg64 .x2) q flags ∧
    Finished b s q (roll t route) result := by
  induction rows generalizing t off idx with
  | nil => exact exhausted entry inv
  | cons h tail ih =>
    simp only [List.length_cons] at total inv
    obtain ⟨value,rest⟩ := contents
    have inside : InTable q off := ⟨idx,by omega,atRow⟩
    have bound : tail.length + 1 ≤ capacity := by
      have lim := entry.valid.2.2.2.1
      omega
    by_cases active : h >>> 32 = 0#64
    · obtain ⟨here,seen,move⟩ := initRow entry inv bound inside value active
      have r : Ready b s q s.mem := ⟨entry.code, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
      have addr : ((s.readReg64 .x1) + off) = (s.readReg64 .x1) + off + bytes 0 := by simp [bytes]
      obtain ⟨later,obs,last⟩ := clearPayload entry (r.store entry (start inside) (nextHeader h))
        move inside addr (Nat.zero_add _)
      have yes : vacant h = true := by simp [vacant,active]
      simp only [List.map_cons,yes,loopSites,loopTrace,scan,vacancy,foundSites,foundTrace,↓reduceIte,
        ← List.append_assoc,allocate]
      refine ⟨here.append later,?_,?_⟩
      · rw [observe_append,seen,obs]
      · rw [roll_append]
        exact last
    · obtain ⟨here,seen,move⟩ := skipRow entry inv bound inside value active
      obtain ⟨later,obs,last⟩ := ih move (idx+1) (by rw [atRow,next]) (by omega) rest
      have no : vacant h = false := by simp [vacant,active]
      simp only [List.map_cons,no,loopSites,loopTrace,scan,vacancy,Bool.false_eq_true,↓reduceIte,
        ← List.append_assoc,BitVec.add_assoc]
      refine ⟨here.append later,?_,?_⟩
      · rw [observe_append,seen]
        exact congrArg (List.append _) obs
      · rw [roll_append]
        exact last

end Libp2p.AllocSlot.ARM64
