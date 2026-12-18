import Proofs.ShellFlushRISCV64Moving
namespace Libp2p.ShellFlush.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers patchWord)
set_option maxRecDepth 19000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {p : Placement} {s t v u : Machine} {base stop : Address} {state : Args}

theorem dispatch {r : Result} {y : Machine} {tr : List Observation}
    (b : Boundary p s base state stop) (linked : Linked p s base state)
    (space : 64 ≤ state.request.room) (fit : r.sent ≤ state.used)
    (status : r.status = 0) (bound : r.error < 2^64)
    (path : Prefix p base stop state y tr t) (l : Live p s base t (destination r))
    (cur : Cursor state t r.sent r.error) (saved : Saved p state stop t)
    (same : Same (Temp p state) s t) :
    report p base state stop r (arrived p s state stop r) y tr := by
  have h : Holds p s state stop s t := ⟨same,saved,same.allOwned⟩
  have fields := Meta.start b same
  unfold destination at l
  by_cases err : r.error = 0
  · rw [if_pos err] at l
    by_cases zero : r.sent = 0
    · rw [report,if_neg (show ¬r.error ≠ 0 from fun bad => bad err),if_pos zero]
      have branch := branch37 b l cur.sent
      rw [if_pos (show word r.sent = 0#64 by rw [zero])] at branch
      refine complete b l.jumped (cur.jumped base (sitePC base 70) 37).sp
        (h.congr rfl) (path.append branch) ?_
      exact endResult status (w := s) (fun ne => (ne zero).elim) (by simp [finish,zero,err])
    · exact moving b linked space fit zero err status path l cur saved same
  · rw [if_neg err] at l
    rw [report,if_pos err]
    by_cases zero : r.sent = 0
    · rw [if_pos zero] at l ⊢
      refine release b linked space fit err path l cur.sp cur.entry cur.events cur.used
        cur.sent cur.error h ?_ ?_
      · simpa only [closedEvent,zero,if_true,Nat.add_zero] using fields
      · exact endResult status (w := s) (fun ne => (ne zero).elim) (by simp [finish,zero,err])
    · rw [if_neg zero] at l ⊢
      refine notify b linked space fit zero bound path l cur.sp cur.entry cur.events cur.used
        cur.sent cur.error h fields.toHeader fields.handle (fun _ => fields) ?_
      exact endResult status (w := s) (fun _ eq => (err eq).elim)
        (by simp [finish,afterEvent,zero,err])

theorem run (b : Boundary p s base state stop) (linked : Linked p s base state)
    (send : Service) (legal : Permitted 11 state.used send) :
    let r := reference state.request state.used send
    let out := arrived p s state stop r
    launch p s base state stop send out (report p base state stop r out) := by
  dsimp only
  apply beginFlush b send legal
  · intro u early abi status same
    have none : reference state.request state.used send =
        ⟨(reference state.request state.used send).status,0,0⟩ := by
      unfold reference
      split <;> first | rfl | (split <;> first | rfl | omega)
    refine ⟨abi,⟨status,s,?_,?_⟩,same.allOwned⟩
    · rw [none];intro bad;exact (bad rfl).elim
    · rw [none];simpa only [finish,if_true,true_or] using same
  · intro nonempty space y tr v path l cur saved same
    have act := (pump_plan legal state.used 0 (by omega) (by omega)).account
    simp only [reference,if_neg nonempty,if_neg (Nat.not_lt.mpr space)] at l cur ⊢
    exact dispatch b linked space act.2.2.1 act.1
      (by have := act.2.2.2.2.2; omega) path l cur saved same

end Libp2p.ShellFlush.RISCV64
