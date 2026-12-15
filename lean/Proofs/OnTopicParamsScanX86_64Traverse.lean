import Proofs.OnTopicParamsScanX86_64Bytes

namespace Libp2p.OnTopicParamsSearch.X86_64
open Libp2p.TopicGet.Scan.X86_64
open X86
open Libp2p.TopicFind
open Libp2p.TopicFind.X86_64 (stepEffect stepEffectWith load cmp branch zero innerBack outerBack)
set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

theorem scan_sites_at (p : Word) (q : Request) (rows : List Entry) :
    scan (name q) 0 [6, 7, 25] (fun _ => [6, 7, 8, 9, 10, 11, 12]) [13] [14, 15]
      (fun _ _ => [16, 17, 18, 19]) [20, 21] [22, 23, 24] p (rows.map Entry.name) = loopSites q rows := by
  unfold loopSites
  generalize (0 : Word) = u
  suffices ∀ v, scan (name q) u [6, 7, 25] (fun _ => [6, 7, 8, 9, 10, 11, 12]) [13] [14, 15]
      (fun _ _ => [16, 17, 18, 19]) [20, 21] [22, 23, 24] p (rows.map Entry.name) =
    scan (name q) u [6, 7, 25] (fun _ => [6, 7, 8, 9, 10, 11, 12]) [13] [14, 15]
      (fun _ _ => [16, 17, 18, 19]) [20, 21] [22, 23, 24] v (rows.map Entry.name) from this u
  induction rows generalizing p with
  | nil => intros; rfl
  | cons e es ih =>
    intro v
    simp only [List.map_cons, scan]
    rw [byte_sites_at,byte_sites_at,ih (p+456) (v+456)]

theorem traverse {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {rows : List Entry} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    (inside : ∀ e ∈ rows, e ∈ q.entries) (remain : i + rows.length = q.entries.length)
    (fields : TableAt (s.mem.readSize .q) s.mem.read (record (s.regs.rdi) q i) rows) :
    Located rights b t (loopSites q rows) ∧
    Found b s q (lookup q i rows) (roll t (loopSites q rows)) ∧
    eventPath t (loopSites q rows) = loopTrace b (proposal (s.regs.rsi) q) (record (s.regs.rdi) q i) (name q) rows := by
  induction rows generalizing i t with
  | nil => exact empty entry inv (by simpa using remain)
  | cons e es ih =>
    have member := inside e List.mem_cons_self
    have bound : i < q.entries.length := by simp only [List.length_cons] at remain; omega
    obtain ⟨read,used,body,rest⟩ := fields
    have later {u : Cpu} (a : Advance b s q u i) :
        Located rights b u ([22, 23, 24] ++ loopSites q es) ∧
        Found b s q (lookup q (i+1) es) (roll u ([22, 23, 24] ++ loopSites q es)) ∧
        eventPath u ([22, 23, 24] ++ loopSites q es) = [plain b 76 7,plain b 83 3,plain b 86 2] ++
          loopTrace b (proposal (s.regs.rsi) q) ((record (s.regs.rdi) q i) + 456) (name q) es := by
      obtain ⟨run,ready,obs⟩ := advance entry a
      obtain ⟨run',done,obs'⟩ := ih ready (fun f h => inside f (.tail _ h))
        (by simp only [List.length_cons] at remain; omega) (by rw [record_next]; exact rest)
      rw [roll_append,eventPath_append,obs,obs',record_next]
      exact ⟨run.append run',done,rfl⟩
    by_cases len : e.length = q.count
    · obtain ⟨run,ready,seen⟩ := startBytes entry inv member bound read used len
      have small := length_bound entry.valid member
      have message := entry.data.2.2.2.1
      obtain ⟨compare,post,trace⟩ := bytes (xs := name q) (ys := e.name) entry ready bound
        (by omega) (by simp) (by simp [len]) (by simpa using message) (by simpa using body)
      simp only [BitVec.add_zero] at trace
      have start := run.append compare
      have view := eventPath_append t [6, 7, 8, 9, 10, 11, 12, 13] (byteSites (name q) e.name)
      rw [seen,trace] at view
      by_cases eq : e.name = name q
      · rw [if_pos eq.symm] at post
        have hit : Found b s q (BitVec.ofNat 64 i) (roll t ([6, 7, 8, 9, 10, 11, 12, 13] ++ byteSites (name q) e.name)) := by
          rw [roll_append]; exact post
        simpa only [loopSites,loopTrace,List.map_cons,scan,lookup,byte_sites_at,byteTrace,
          eq,if_true,List.append_nil,List.nil_append,List.cons_append] using
          And.intro start (And.intro hit view)
      · rw [if_neg (Ne.symm eq)] at post
        obtain ⟨more,done,obs⟩ := later post
        have extend := compare.append more
        have all := run.append extend
        have view' := eventPath_append t [6, 7, 8, 9, 10, 11, 12, 13] (byteSites (name q) e.name ++ ([22, 23, 24] ++ loopSites q es))
        rw [seen,eventPath_append _ (byteSites (name q) e.name),trace,obs] at view'
        have result : Found b s q (lookup q (i+1) es)
            (roll t ([6, 7, 8, 9, 10, 11, 12, 13] ++ (byteSites (name q) e.name ++ ([22, 23, 24] ++ loopSites q es)))) := by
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
      have view := eventPath_append t [6, 7, 8, 9, 10, 11, 12] ([22, 23, 24] ++ loopSites q es)
      rw [seen,obs] at view
      have result : Found b s q (lookup q (i+1) es) (roll t ([6, 7, 8, 9, 10, 11, 12] ++ ([22, 23, 24] ++ loopSites q es))) := by
        rw [roll_append]; exact done
      unfold loopSites loopTrace
      rw [List.map_cons,scan,scan,scan_sites_at]
      simpa only [lookup,entry_length,name_length,len,neq,if_false,List.append_nil,List.nil_append,
        List.cons_append,loopTrace] using And.intro all (And.intro result view)

end Libp2p.OnTopicParamsSearch.X86_64
