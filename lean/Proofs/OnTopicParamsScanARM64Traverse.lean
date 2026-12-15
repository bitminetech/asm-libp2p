import Proofs.OnTopicParamsScanARM64Bytes

namespace Libp2p.OnTopicParamsSearch.ARM64
open Libp2p.TopicGet.Scan.ARM64 hiding Word
open Arm64
open Libp2p.TopicFind
open Libp2p.TopicFind.ARM64 (stepEffect load write)
set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

theorem scan_sites_at (p : Word) (q : Request) (rows : List Entry) :
    scan (name q) 0 [7, 8, 29] (fun _ => [7, 8, 9, 10, 11, 12, 13, 14]) [15] [16, 17]
      (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] [26, 27, 28] p (rows.map Entry.name) = loopSites q rows := by
  unfold loopSites
  generalize (0 : Word) = u
  suffices ∀ v, scan (name q) u [7, 8, 29] (fun _ => [7, 8, 9, 10, 11, 12, 13, 14]) [15] [16, 17]
      (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] [26, 27, 28] p (rows.map Entry.name) =
    scan (name q) u [7, 8, 29] (fun _ => [7, 8, 9, 10, 11, 12, 13, 14]) [15] [16, 17]
      (fun _ _ => [18, 19, 20, 21, 22, 23]) [24, 25] [26, 27, 28] v (rows.map Entry.name) from this u
  induction rows generalizing p with
  | nil => intros; rfl
  | cons e es ih =>
    intro v
    simp only [List.map_cons, scan]
    rw [byte_sites_at,byte_sites_at,ih (p+456) (v+456)]

theorem traverse {b : Word} {s t : State} {q : Request} {rows : List Entry} {i : Nat}
    (entry : CallBoundary b s q) (inv : Invariant b s q t i)
    (inside : ∀ e ∈ rows, e ∈ q.entries) (remain : i + rows.length = q.entries.length)
    (fields : TableAt s.mem.read64 s.mem.read8 (record (s.readReg64 .x0) q i) rows) :
    Located b t (loopSites q rows) ∧
    Found b s q (lookup q i rows) (roll t (loopSites q rows)) ∧
    observePath t (loopSites q rows) = loopTrace b (proposal (s.readReg64 .x1) q) (record (s.readReg64 .x0) q i) (name q) rows := by
  induction rows generalizing i t with
  | nil => exact empty entry inv (by simpa using remain)
  | cons e es ih =>
    have member := inside e List.mem_cons_self
    have bound : i < q.entries.length := by simp only [List.length_cons] at remain; omega
    obtain ⟨read,used,body,rest⟩ := fields
    have later {u : State} (a : Advance b s q u i) :
        Located b u ([26, 27, 28] ++ loopSites q es) ∧
        Found b s q (lookup q (i+1) es) (roll u ([26, 27, 28] ++ loopSites q es)) ∧
        observePath u ([26, 27, 28] ++ loopSites q es) = [(b+104,[]),(b+108,[]),(b+112,[])] ++
          loopTrace b (proposal (s.readReg64 .x1) q) ((record (s.readReg64 .x0) q i) + 456) (name q) es := by
      obtain ⟨run,ready,obs⟩ := advance entry a
      obtain ⟨run',done,obs'⟩ := ih ready (fun f h => inside f (.tail _ h))
        (by simp only [List.length_cons] at remain; omega) (by rw [record_next]; exact rest)
      rw [roll_append,observe_append,obs,obs',record_next]
      exact ⟨run.append run',done,rfl⟩
    by_cases len : e.length = q.count
    · obtain ⟨run,ready,seen⟩ := startBytes entry inv member bound read used len
      have small := length_bound entry.valid member
      have message := entry.data.2.2.2.1
      obtain ⟨compare,post,trace⟩ := bytes (xs := name q) (ys := e.name) entry ready bound
        (by omega) (by simp) (by simp [len]) (by simpa using message) (by simpa using body)
      simp only [BitVec.add_zero] at trace
      have start := run.append compare
      have view := observe_append t [7, 8, 9, 10, 11, 12, 13, 14, 15] (byteSites (name q) e.name)
      rw [seen,trace] at view
      by_cases eq : e.name = name q
      · rw [if_pos eq.symm] at post
        have hit : Found b s q (BitVec.ofNat 64 i) (roll t ([7, 8, 9, 10, 11, 12, 13, 14, 15] ++ byteSites (name q) e.name)) := by
          rw [roll_append]; exact post
        simpa only [loopSites,loopTrace,List.map_cons,scan,lookup,byte_sites_at,byteTrace,
          eq,if_true,List.append_nil,List.nil_append,List.cons_append] using
          And.intro start (And.intro hit view)
      · rw [if_neg (Ne.symm eq)] at post
        obtain ⟨more,done,obs⟩ := later post
        have extend := compare.append more
        have all := run.append extend
        have view' := observe_append t [7, 8, 9, 10, 11, 12, 13, 14, 15] (byteSites (name q) e.name ++ ([26, 27, 28] ++ loopSites q es))
        rw [seen,observe_append _ (byteSites (name q) e.name),trace,obs] at view'
        have result : Found b s q (lookup q (i+1) es)
            (roll t ([7, 8, 9, 10, 11, 12, 13, 14, 15] ++ (byteSites (name q) e.name ++ ([26, 27, 28] ++ loopSites q es)))) := by
          rw [roll_append,roll_append]; exact done
        unfold loopSites loopTrace
        rw [List.map_cons,scan,scan,byte_sites_at,scan_sites_at]
        simpa only [lookup,entry_length,name_length,len,eq,if_true,if_false,List.append_assoc,
          List.nil_append,List.cons_append,byteTrace,loopTrace] using And.intro all (And.intro result view')
    · have neq : e.name ≠ name q := by
        intro h
        exact len (by simpa using congrArg List.length h)
      obtain ⟨run,a,seen⟩ := wrongLength entry inv member bound read used len
      obtain ⟨more,done,obs⟩ := later a
      have all := run.append more
      have view := observe_append t [7, 8, 9, 10, 11, 12, 13, 14] ([26, 27, 28] ++ loopSites q es)
      rw [seen,obs] at view
      have result : Found b s q (lookup q (i+1) es) (roll t ([7, 8, 9, 10, 11, 12, 13, 14] ++ ([26, 27, 28] ++ loopSites q es))) := by
        rw [roll_append]; exact done
      unfold loopSites loopTrace
      rw [List.map_cons,scan,scan,scan_sites_at]
      simpa only [lookup,entry_length,name_length,len,neq,if_false,List.append_nil,List.nil_append,
        List.cons_append,loopTrace] using And.intro all (And.intro result view)

end Libp2p.OnTopicParamsSearch.ARM64
