import Proofs.DontwantX86_64Bytes

namespace Libp2p.Dontwant.X86_64
open X86
set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

theorem scan_sites_at (p : Nat) (q : Request) (rows : List Entry) :
    scan q 0 [7, 8, 28, 29] (fun _ => [7, 8, 9, 10, 11]) (fun _ => [12, 13, 14, 15]) [16] [17, 18]
    (fun _ _ => [19, 20, 21, 22]) [23, 24] [25, 26, 27] [30] (fun _ => 0) p rows = loopSites q rows := by
  unfold loopSites
  suffices ∀ v, scan q 0 [7, 8, 28, 29] (fun _ => [7, 8, 9, 10, 11]) (fun _ => [12, 13, 14, 15]) [16] [17, 18]
    (fun _ _ => [19, 20, 21, 22]) [23, 24] [25, 26, 27] [30] (fun _ => 0) p rows =
    scan q 0 [7, 8, 28, 29] (fun _ => [7, 8, 9, 10, 11]) (fun _ => [12, 13, 14, 15]) [16] [17, 18]
    (fun _ _ => [19, 20, 21, 22]) [23, 24] [25, 26, 27] [30] (fun _ => 0) v rows from this 0
  induction rows generalizing p with
  | nil => intros; rfl
  | cons e es ih =>
    intro v
    simp only [scan]
    rw [ih (p+1) (v+1)]

theorem traverse {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {rows : List Entry} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    (inside : ∀ e ∈ rows, e ∈ q.entries) (remain : i + rows.length = q.entries.length)
    (fields : TableAt (s.mem.readSize .q) s.mem.read s.regs.rdi q i rows) :
    Located rights b t (loopSites q rows) ∧
    Found b s (lookup q rows) (roll t (loopSites q rows)) ∧
    eventPath t (loopSites q rows) = loopTrace b s.regs.rdi s.regs.rsi s.regs.rdx q i rows := by
  induction rows generalizing i t with
  | nil => exact empty entry inv (by simpa using remain)
  | cons e es ih =>
    have member := inside e List.mem_cons_self
    have bound : i < q.entries.length := by simp only [List.length_cons] at remain; omega
    obtain ⟨read,stamp,body,rest⟩ := fields
    have later {u : Cpu} (a : Advance b s q u i) :
        Located rights b u ([25, 26, 27] ++ loopSites q es) ∧
        Found b s (lookup q es) (roll u ([25, 26, 27] ++ loopSites q es)) ∧
        eventPath u ([25, 26, 27] ++ loopSites q es) = [plain b 95 4,plain b 99 3,plain b 102 2] ++
          loopTrace b s.regs.rdi s.regs.rsi s.regs.rdx q (i+1) es := by
      obtain ⟨run,ready,obs⟩ := advance entry a bound
      obtain ⟨run',done,obs'⟩ := ih ready (fun f h => inside f (.tail _ h))
        (by simp only [List.length_cons] at remain; omega) rest
      rw [roll_append,eventPath_append,obs,obs']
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
          have view := eventPath_append t [7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (byteSites (name q) e.name ++ [30])
          rw [seen,eventPath_append _ (byteSites (name q) e.name),trace,obs] at view
          have result : Found b s 1 (roll t ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ++ (byteSites (name q) e.name ++ [30]))) := by
            rw [roll_append,roll_append]; exact done
          unfold loopSites loopTrace
          rw [scan,scan,byte_sites_at,scan_sites_at]
          simpa only [lookup,matchesID,len,young,eq,if_true,if_false,true_and,false_and,and_false,
            List.append_assoc,List.append_nil,List.nil_append,List.cons_append,byteTrace,loopTrace,proposal] using
            And.intro total (And.intro result view)
        · rw [if_neg (Ne.symm eq)] at post
          obtain ⟨more,done,obs⟩ := later post
          have total := run.append (compare.append more)
          have view := eventPath_append t [7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (byteSites (name q) e.name ++ ([25, 26, 27] ++ loopSites q es))
          rw [seen,eventPath_append _ (byteSites (name q) e.name),trace,obs] at view
          have result : Found b s (lookup q es) (roll t ([7, 8, 9, 10, 11, 12, 13, 14, 15, 16] ++ (byteSites (name q) e.name ++ ([25, 26, 27] ++ loopSites q es)))) := by
            rw [roll_append,roll_append]; exact done
          unfold loopSites loopTrace
          rw [scan,scan,byte_sites_at,scan_sites_at]
          simpa only [lookup,matchesID,len,young,eq,if_true,if_false,true_and,false_and,and_false,
            List.append_assoc,List.append_nil,List.nil_append,List.cons_append,byteTrace,loopTrace,proposal] using
            And.intro total (And.intro result view)
      · obtain ⟨run,a,seen⟩ := expired entry inv member bound read stamp len young
        obtain ⟨more,done,obs⟩ := later a
        have total := run.append more
        have view := eventPath_append t [7, 8, 9, 10, 11, 12, 13, 14, 15] ([25, 26, 27] ++ loopSites q es)
        rw [seen,obs] at view
        have result : Found b s (lookup q es) (roll t ([7, 8, 9, 10, 11, 12, 13, 14, 15] ++ ([25, 26, 27] ++ loopSites q es))) := by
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
      have view := eventPath_append t [7, 8, 9, 10, 11] ([25, 26, 27] ++ loopSites q es)
      rw [seen,obs] at view
      have result : Found b s (lookup q es) (roll t ([7, 8, 9, 10, 11] ++ ([25, 26, 27] ++ loopSites q es))) := by
        rw [roll_append]; exact done
      unfold loopSites loopTrace
      rw [scan,scan,scan_sites_at]
      simpa only [lookup,matchesID,len,neq,if_true,if_false,true_and,false_and,and_false,
        List.append_assoc,List.append_nil,List.nil_append,List.cons_append,byteTrace,loopTrace,proposal] using
        And.intro total (And.intro result view)

end Libp2p.Dontwant.X86_64
