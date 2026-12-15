import Proofs.PromiseKeepRISCV64Visit

namespace Libp2p.PromiseKeep.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

theorem scan_table {p : Placement} {s t m : Machine} {base state query stop row : Address}
    {q : Request} (b : Boundary p s base state query stop q)
    (rows : List Entry) (live : Live p s base t 3) (inv : Invariant q m t state row rows.length)
    (idx : Nat) (u : Unseen p s m state query idx)
    (atRow : row = record query idx) (total : idx + rows.length = capacity)
    (contents : Table (fun a => mappedBytes (p.view s) a 8) (fun a => mappedBytes (p.view s) a 1) q row rows) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query stop q) t
      (loopTrace base state row q.count (rows.map (classify q))) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (sweep (store p) q row m rows).mem := by
  induction rows generalizing t row idx m with
  | nil =>
    have h3 := test3 b live inv.count
    rw [if_pos (show BitVec.ofNat 64 ([] : List Entry).length = 0#64 from rfl)] at h3
    obtain ⟨f,run,stable,status,mem⟩ := finish b 24 25 live.jumped 0 rfl rfl rfl (by decide) (by decide)
    exact ⟨f, h3 _ _ run, stable, status, mem.trans inv.same⟩
  | cons e tail ih =>
    simp only [List.length_cons] at total inv
    have lt : idx < capacity := by omega
    obtain ⟨value,length,data,rest⟩ := contents
    obtain ⟨mid,pre,alive,after⟩ := visit b u atRow lt (by omega) live inv value length data
    have more : Unseen p s (if classify q e = .checked true then store p m row free else m)
        state query (idx+1) := by
      split
      · exact u.mark b lt atRow
      · exact u.advance
    obtain ⟨f,run,stable,status,mem⟩ := ih alive after (idx+1) more
      (by rw [atRow]; exact next _ _) (by omega) rest
    exact ⟨f,pre _ _ run,stable,status,mem⟩

end Libp2p.PromiseKeep.RISCV64
