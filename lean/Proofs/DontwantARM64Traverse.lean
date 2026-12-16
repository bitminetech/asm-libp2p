import Proofs.DontwantARM64Bytes

namespace Libp2p.Dontwant.ARM64
open Arm64
set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

theorem scan_sites_at (p : Nat) (q : Request) (rows : List Entry) :
    scan q 0 [11, 33, 34] (fun _ => [11, 12, 13, 14]) (fun _ => [15, 16, 17, 18]) [19] [20, 21]
    (fun _ _ => [22, 23, 24, 25, 26, 27]) [28, 29] [30, 31, 32] [35] (fun _ => 0) p rows = loopSites q rows := by
  unfold loopSites
  suffices ∀ v, scan q 0 [11, 33, 34] (fun _ => [11, 12, 13, 14]) (fun _ => [15, 16, 17, 18]) [19] [20, 21]
    (fun _ _ => [22, 23, 24, 25, 26, 27]) [28, 29] [30, 31, 32] [35] (fun _ => 0) p rows =
    scan q 0 [11, 33, 34] (fun _ => [11, 12, 13, 14]) (fun _ => [15, 16, 17, 18]) [19] [20, 21]
    (fun _ _ => [22, 23, 24, 25, 26, 27]) [28, 29] [30, 31, 32] [35] (fun _ => 0) v rows from this 0
  induction rows generalizing p with
  | nil => intros; rfl
  | cons e es ih =>
    intro v
    simp only [scan]
    rw [ih (p+1) (v+1)]

theorem traverse {b : Word} {s t : State} {q : Request} {rows : List Entry} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    (inside : ∀ e ∈ rows, e ∈ q.entries) (remain : i + rows.length = q.entries.length)
    (fields : TableAt s.mem.read64 s.mem.read8 (s.readReg64 .x0) q i rows) :
    Located b t (loopSites q rows) ∧
    Found b s (lookup q rows) (roll t (loopSites q rows)) ∧
    observePath t (loopSites q rows) = loopTrace b (s.readReg64 .x0) (s.readReg64 .x1) q i rows := by
  induction rows generalizing i t with
  | nil => exact empty entry inv (by simpa using remain)
  | cons e es ih =>
    have member := inside e List.mem_cons_self
    have bound : i < q.entries.length := by simp only [List.length_cons] at remain; omega
    obtain ⟨read,stamp,body,rest⟩ := fields
    have later {u : State} (a : Advance b s q u i) :
        Located b u ([30, 31, 32] ++ loopSites q es) ∧
        Found b s (lookup q es) (roll u ([30, 31, 32] ++ loopSites q es)) ∧
        observePath u ([30, 31, 32] ++ loopSites q es) = [(b+120,[]),(b+124,[]),(b+128,[])] ++
          loopTrace b (s.readReg64 .x0) (s.readReg64 .x1) q (i+1) es := by
      obtain ⟨run,ready,obs⟩ := advance entry a bound
      obtain ⟨run',done,obs'⟩ := ih ready (fun f h => inside f (.tail _ h))
        (by simp only [List.length_cons] at remain; omega) rest
      rw [roll_append,observe_append,obs,obs']
      exact ⟨run.append run',done,rfl⟩
    by_cases len : e.length = q.count
    · by_cases young : live q e
      · obtain ⟨run,ready,seen⟩ := startBytes entry inv member bound read stamp len young
        have small := length_bound entry.valid member
        have message := entry.data.2.2.2.2.2.2.1
        obtain ⟨compare,post,trace⟩ := bytes (xs := name q) (ys := e.name) entry ready bound
          (by omega) (by simp) (by simp [len]) (by simpa [proposal] using message) (by simpa using body)
        simp only [BitVec.add_zero] at trace
        by_cases eq : e.name = name q
        · rw [if_pos eq.symm] at post
          obtain ⟨more,done,obs⟩ := success entry post
          have total := run.append (compare.append more)
          have view := observe_append t [11, 12, 13, 14, 15, 16, 17, 18, 19] (byteSites (name q) e.name ++ [35])
          rw [seen,observe_append _ (byteSites (name q) e.name),trace,obs] at view
          have result : Found b s 1 (roll t ([11, 12, 13, 14, 15, 16, 17, 18, 19] ++ (byteSites (name q) e.name ++ [35]))) := by
            rw [roll_append,roll_append]; exact done
          unfold loopSites loopTrace
          rw [scan,scan,byte_sites_at,scan_sites_at]
          simpa only [lookup,matchesID,len,young,eq,if_true,if_false,true_and,false_and,and_false,
            List.append_assoc,List.append_nil,List.nil_append,List.cons_append,byteTrace,loopTrace,proposal] using
            And.intro total (And.intro result view)
        · rw [if_neg (Ne.symm eq)] at post
          obtain ⟨more,done,obs⟩ := later post
          have total := run.append (compare.append more)
          have view := observe_append t [11, 12, 13, 14, 15, 16, 17, 18, 19] (byteSites (name q) e.name ++ ([30, 31, 32] ++ loopSites q es))
          rw [seen,observe_append _ (byteSites (name q) e.name),trace,obs] at view
          have result : Found b s (lookup q es) (roll t ([11, 12, 13, 14, 15, 16, 17, 18, 19] ++ (byteSites (name q) e.name ++ ([30, 31, 32] ++ loopSites q es)))) := by
            rw [roll_append,roll_append]; exact done
          unfold loopSites loopTrace
          rw [scan,scan,byte_sites_at,scan_sites_at]
          simpa only [lookup,matchesID,len,young,eq,if_true,if_false,true_and,false_and,and_false,
            List.append_assoc,List.append_nil,List.nil_append,List.cons_append,byteTrace,loopTrace,proposal] using
            And.intro total (And.intro result view)
      · obtain ⟨run,a,seen⟩ := expired entry inv member bound read stamp len young
        obtain ⟨more,done,obs⟩ := later a
        have total := run.append more
        have view := observe_append t [11, 12, 13, 14, 15, 16, 17, 18] ([30, 31, 32] ++ loopSites q es)
        rw [seen,obs] at view
        have result : Found b s (lookup q es) (roll t ([11, 12, 13, 14, 15, 16, 17, 18] ++ ([30, 31, 32] ++ loopSites q es))) := by
          rw [roll_append]; exact done
        unfold loopSites loopTrace
        rw [scan,scan,scan_sites_at]
        simpa only [lookup,matchesID,len,young,if_true,if_false,true_and,false_and,and_false,
          List.append_assoc,List.append_nil,List.nil_append,List.cons_append,byteTrace,loopTrace,proposal] using
          And.intro total (And.intro result view)
    · have neq : e.name ≠ name q := by
        intro h
        exact len (by simpa using congrArg List.length h)
      obtain ⟨run,a,seen⟩ := wrongLength entry inv member bound read stamp len
      obtain ⟨more,done,obs⟩ := later a
      have total := run.append more
      have view := observe_append t [11, 12, 13, 14] ([30, 31, 32] ++ loopSites q es)
      rw [seen,obs] at view
      have result : Found b s (lookup q es) (roll t ([11, 12, 13, 14] ++ ([30, 31, 32] ++ loopSites q es))) := by
        rw [roll_append]; exact done
      unfold loopSites loopTrace
      rw [scan,scan,scan_sites_at]
      simpa only [lookup,matchesID,len,neq,if_true,if_false,true_and,false_and,and_false,
        List.append_assoc,List.append_nil,List.nil_append,List.cons_append,byteTrace,loopTrace,proposal] using
        And.intro total (And.intro result view)

end Libp2p.Dontwant.ARM64
