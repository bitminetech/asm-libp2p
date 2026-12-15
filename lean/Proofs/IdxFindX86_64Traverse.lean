import Proofs.IdxFindX86_64Bytes

namespace Libp2p.IdxFind.X86_64
open X86
set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

theorem scan_sites_at (p : Nat) (q : Request) (rows : List Entry) :
    scan (name q) 0 [1, 2, 3, 4, 5, 28] (fun _ => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]) [14] [15, 16]
    (fun _ _ => [17, 18, 19, 20]) [21, 22] [23, 24, 25, 26, 27] (fun _ => 0) p (rows.map Entry.name) = loopSites q rows := by
  unfold loopSites
  suffices ∀ v, scan (name q) 0 [1, 2, 3, 4, 5, 28] (fun _ => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]) [14] [15, 16]
    (fun _ _ => [17, 18, 19, 20]) [21, 22] [23, 24, 25, 26, 27] (fun _ => 0) p (rows.map Entry.name) =
    scan (name q) 0 [1, 2, 3, 4, 5, 28] (fun _ => [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]) [14] [15, 16]
    (fun _ _ => [17, 18, 19, 20]) [21, 22] [23, 24, 25, 26, 27] (fun _ => 0) v (rows.map Entry.name) from this 0
  induction rows generalizing p with
  | nil => intros; rfl
  | cons e es ih =>
    intro v
    simp only [List.map_cons, scan]
    rw [ih (p+1) (v+1)]

theorem traverse {rights : Rights} {b : Word} {s t : Cpu} {q : Request} {rows : List Entry} {i : Nat}
    (entry : Boundary rights b s q) (inv : Invariant b s q t i)
    (inside : ∀ e ∈ rows, e ∈ q.entries) (remain : i + rows.length = q.entries.length)
    (drop : q.entries.drop i = rows)
    (fields : TableAt (s.mem.readSize .q) (fun a => (s.mem.readSize .d a).setWidth 32) s.mem.read s.regs.rdi q i rows) :
    Located rights b t (loopSites q rows) ∧
    Found b s (lookup q rows) (roll t (loopSites q rows)) ∧
    eventPath t (loopSites q rows) = loopTrace b s.regs.rdi s.regs.rsi q i rows := by
  induction rows generalizing i t with
  | nil => exact empty entry inv (by simpa using remain) fields
  | cons e es ih =>
    have member := inside e List.mem_cons_self
    have bound : i < q.entries.length := by simp only [List.length_cons] at remain; omega
    obtain ⟨used,read,body,rest⟩ := fields
    have atRow := row_at drop
    have laterRows : q.entries.drop (i+1) = es := by rw [←List.drop_drop,drop]; rfl
    have later {u : Cpu} (a : Advance b s q u i) :
        Located rights b u ([23, 24, 25, 26, 27] ++ loopSites q es) ∧
        Found b s (lookup q es) (roll u ([23, 24, 25, 26, 27] ++ loopSites q es)) ∧
        eventPath u ([23, 24, 25, 26, 27] ++ loopSites q es) = [plain b 75 3,plain b 78 2,⟨b+80,4,some (s.regs.rsi+8,8),none⟩,plain b 84 4,plain b 88 2] ++
          loopTrace b s.regs.rdi s.regs.rsi q (i+1) es := by
      obtain ⟨run,ready,obs⟩ := advance entry a
      obtain ⟨run',done,obs'⟩ := ih ready (fun f h => inside f (.tail _ h))
        (by simp only [List.length_cons] at remain; omega) laterRows rest
      rw [roll_append,eventPath_append,obs,obs']
      exact ⟨run.append run',done,rfl⟩
    by_cases len : e.length = q.count
    · obtain ⟨run,ready,seen⟩ := startBytes entry inv member bound atRow used read len
      have small := length_bound entry.valid member
      have message := entry.data.2.2.2.2.2.2.1
      obtain ⟨compare,post,trace⟩ := bytes (xs := name q) (ys := e.name) entry ready bound
        (by omega) (by simp) (by simp [len]) (by simpa using message) (by simpa using body)
      simp only [BitVec.add_zero] at trace
      have start := run.append compare
      have view := eventPath_append t [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (byteSites (name q) e.name)
      rw [seen,trace] at view
      by_cases eq : e.name = name q
      · rw [if_pos eq.symm] at post
        have hit : Found b s (BitVec.ofNat 64 e.index) (roll t ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] ++ byteSites (name q) e.name)) := by
          rw [roll_append,←atRow]; exact post
        simpa only [loopSites,loopTrace,List.map_cons,scan,lookup,byte_sites_at,byteTrace,
          eq,if_true,List.append_nil,List.nil_append,List.cons_append] using
          And.intro start (And.intro hit view)
      · rw [if_neg (Ne.symm eq)] at post
        obtain ⟨more,done,obs⟩ := later post
        have extend := compare.append more
        have all := run.append extend
        have view' := eventPath_append t [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] (byteSites (name q) e.name ++ ([23, 24, 25, 26, 27] ++ loopSites q es))
        rw [seen,eventPath_append _ (byteSites (name q) e.name),trace,obs] at view'
        have result : Found b s (lookup q es)
            (roll t ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] ++ (byteSites (name q) e.name ++ ([23, 24, 25, 26, 27] ++ loopSites q es)))) := by
          rw [roll_append,roll_append]; exact done
        unfold loopSites loopTrace
        rw [List.map_cons,scan,scan,byte_sites_at,scan_sites_at]
        simpa only [lookup,entry_length,name_length,len,eq,if_true,if_false,List.append_assoc,
          List.nil_append,List.cons_append,byteTrace,loopTrace] using And.intro all (And.intro result view')
    · have neq : e.name ≠ name q := by
        intro h
        exact len (by simpa using congrArg List.length h)
      obtain ⟨run,a,seen⟩ := wrongLength entry inv member bound atRow used read len
      obtain ⟨more,done,obs⟩ := later a
      have all := run.append more
      have view := eventPath_append t [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ([23, 24, 25, 26, 27] ++ loopSites q es)
      rw [seen,obs] at view
      have result : Found b s (lookup q es) (roll t ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] ++ ([23, 24, 25, 26, 27] ++ loopSites q es))) := by
        rw [roll_append]; exact done
      unfold loopSites loopTrace
      rw [List.map_cons,scan,scan,scan_sites_at]
      simpa only [lookup,entry_length,name_length,len,neq,if_false,List.append_nil,List.nil_append,
        List.cons_append,loopTrace] using And.intro all (And.intro result view)

end Libp2p.IdxFind.X86_64
