import Proofs.AllocSlotX86_64Visit
import Requirements.AllocSlotX86_64Equal

namespace Libp2p.AllocSlot.X86_64
open X86
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 9000000
set_option maxRecDepth 7500
set_option linter.unusedSimpArgs false


theorem scan_table {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {off : Word}
    (entry : Boundary rights b s q) (rows : List Word) (inv : Invariant b s t off rows.length q)
    (idx : Nat) (atRow : off = atIndex q idx) (total : idx + rows.length = q.heads.length)
    (contents : Table (s.mem.readSize .q) s.regs.rsi q off rows) :
    let flags := rows.map vacant
    let route := loopSites q flags
    let result := match vacancy q off rows with
      | none => store s.mem s.regs.rdx 0
      | some (key,h) => allocate store s.regs.rsi s.regs.rdx q s.mem key h
    Located rights b t route ∧ eventPath t route = loopTrace b (s.regs.rsi + off) s.regs.rdx s.regs.rsp q flags ∧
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
      have r : Ready b s q s.mem := ⟨entry.codeImage, rfl, fun _ _ => rfl⟩
      have addr : (s.regs.rsi + off) = s.regs.rsi + off + bytes 0 := by simp [bytes]
      obtain ⟨later,obs,last⟩ := clearPayload entry (r.store entry (start inside) (nextHeader h))
        move inside addr (Nat.zero_add _)
      have yes : vacant h = true := by simp [vacant,active]
      simp only [List.map_cons,yes,loopSites,loopTrace,scan,vacancy,foundSites,foundTrace,↓reduceIte,
        ← List.append_assoc,allocate]
      refine ⟨here.append later,?_,?_⟩
      · rw [eventPath_append,seen,obs]
      · rw [roll_append]
        exact last
    · obtain ⟨here,seen,move⟩ := skipRow entry inv bound inside value active
      obtain ⟨later,obs,last⟩ := ih move (idx+1) (by rw [atRow,next]) (by omega) rest
      have no : vacant h = false := by simp [vacant,active]
      simp only [List.map_cons,no,loopSites,loopTrace,scan,vacancy,Bool.false_eq_true,↓reduceIte,
        ← List.append_assoc,BitVec.add_assoc]
      refine ⟨here.append later,?_,?_⟩
      · rw [eventPath_append,seen]
        exact congrArg (List.append _) obs
      · rw [roll_append]
        exact last

end Libp2p.AllocSlot.X86_64
