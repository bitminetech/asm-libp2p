import Proofs.ConnPendingARM64Loop

namespace Libp2p.ConnPending.ARM64
open Arm64
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000

theorem traverse {b : Word} {s t : State} {q : Request} {rows : List Entry}
    (entry : CallBoundary b s q) (inv : Scanning s t q)
    (cur : t.readReg64 .x4 = headIndex rows) (pos : t.pc = b + 44#64)
    (sub : ∀ e ∈ rows, e ∈ q.chain) (data : ChainAt s.mem.read64 (s.readReg64 .x0) q rows) :
    ∃ u, Chunk b t (scan (s.readReg64 .x0) q (pieces b (s.readReg64 .x1)) rows) u ∧
      Found b s u (lookup q rows) := by
  induction rows generalizing t with
  | nil => exact absent entry inv pos cur
  | cons e es ih =>
    obtain ⟨flags,window,credit,queue,next,rest⟩ := data
    have inside := sub e List.mem_cons_self
    have skip {a : State} (c : Candidate s a q e) (l : a.pc = b + 128#64) :
        ∃ w, Chunk b a ((pieces b (s.readReg64 .x1)).advance (record (s.readReg64 .x0) q e) ++
          scan (s.readReg64 .x0) q (pieces b (s.readReg64 .x1)) es) w ∧ Found b s w (lookup q es) := by
      obtain ⟨v,hop,saved,key,atNext⟩ := advance (es := es) entry c l inside next
      obtain ⟨w,tail,ready⟩ := ih saved key atNext (fun f h => sub f (.tail _ h)) rest
      exact ⟨w,hop.append tail,ready⟩
    obtain ⟨u1,p1,c1,reg1,l1⟩ := inspectFlags entry inv pos cur inside flags
    by_cases h1 : e.control ≠ 0#64
    · rw [if_pos h1] at l1
      have ready : Found b s u1 1#64 := ⟨l1,c1.mem,c1.live,c1.out,c1.link,c1.one⟩
      refine ⟨u1,?_,?_⟩
      · simpa [scan,visit,active,h1,List.append_assoc] using p1
      · simpa [lookup_cons,active,h1] using ready
    rw [if_neg h1] at l1
    simp at h1
    obtain ⟨u2,p2,c2,l2⟩ := inspectFIN entry c1 l1 reg1
    by_cases h2 : e.fin = 8#64
    · rw [if_pos h2] at l2
      have ready : Found b s u2 1#64 := ⟨l2,c2.mem,c2.live,c2.out,c2.link,c2.one⟩
      refine ⟨u2,?_,?_⟩
      · simpa [scan,visit,active,h1,h2,List.append_assoc] using (p1.append p2)
      · simpa [lookup_cons,active,h1,h2] using ready
    rw [if_neg h2] at l2
    obtain ⟨u3,p3,c3,l3⟩ := inspectCredit entry c2 l2 inside credit
    by_cases h3 : e.credit ≠ 0#64
    · rw [if_pos h3] at l3
      have ready : Found b s u3 1#64 := ⟨l3,c3.mem,c3.live,c3.out,c3.link,c3.one⟩
      refine ⟨u3,?_,?_⟩
      · simpa [scan,visit,active,h1,h2,h3,List.append_assoc] using (p1.append (p2.append p3))
      · simpa [lookup_cons,active,h1,h2,h3] using ready
    rw [if_neg h3] at l3
    simp at h3
    obtain ⟨u4,p4,c4,l4⟩ := inspectQueue entry c3 l3 inside queue
    by_cases h4 : e.queue = sentinel
    · rw [if_pos h4] at l4
      obtain ⟨w,tail,ready⟩ := skip c4 l4
      refine ⟨w,?_,?_⟩
      · simpa [scan,visit,active,h1,h2,h3,h4,List.append_assoc] using (p1.append (p2.append (p3.append (p4.append tail))))
      · simpa [lookup_cons,active,h1,h2,h3,h4] using ready
    rw [if_neg h4] at l4
    obtain ⟨u5,p5,c5,l5⟩ := inspectMux entry c4 l4
    by_cases h5 : q.yamux = 0#64
    · rw [if_pos h5] at l5
      have ready : Found b s u5 1#64 := ⟨l5,c5.mem,c5.live,c5.out,c5.link,c5.one⟩
      refine ⟨u5,?_,?_⟩
      · simpa [scan,visit,active,h1,h2,h3,h4,h5,List.append_assoc] using (p1.append (p2.append (p3.append (p4.append p5))))
      · simpa [lookup_cons,active,h1,h2,h3,h4,h5] using ready
    rw [if_neg h5] at l5
    obtain ⟨u6,p6,c6,l6⟩ := inspectWindow entry c5 l5 inside window
    by_cases h6 : e.window ≠ 0#64
    · rw [if_pos h6] at l6
      have ready : Found b s u6 1#64 := ⟨l6,c6.mem,c6.live,c6.out,c6.link,c6.one⟩
      refine ⟨u6,?_,?_⟩
      · simpa [scan,visit,active,h1,h2,h3,h4,h5,h6,List.append_assoc] using (p1.append (p2.append (p3.append (p4.append (p5.append p6)))))
      · simpa [lookup_cons,active,h1,h2,h3,h4,h5,h6] using ready
    rw [if_neg h6] at l6
    simp at h6
    obtain ⟨w,tail,ready⟩ := skip c6 l6
    refine ⟨w,?_,?_⟩
    · simpa [scan,visit,active,h1,h2,h3,h4,h5,h6,List.append_assoc] using (p1.append (p2.append (p3.append (p4.append (p5.append (p6.append tail))))))
    · simpa [lookup_cons,active,h1,h2,h3,h4,h5,h6] using ready

theorem walk {b : Word} {s : State} {q : Request} (entry : CallBoundary b s q) :
    ∃ u, Chunk b s (pathTrace b (s.readReg64 .x0) (s.readReg64 .x1) q) u ∧ Found b s u (reference q) := by
  obtain ⟨u1,p1,c1,l1⟩ := start entry
  by_cases h1 : q.pings ≠ 0#64
  · rw [if_pos h1] at l1
    have ready : Found b s u1 1#64 := ⟨l1,c1.mem,c1.live,c1.out,c1.link,c1.one⟩
    exact ⟨u1,by simpa [pathTrace,h1] using p1,by simpa [reference,h1] using ready⟩
  rw [if_neg h1] at l1
  simp at h1
  obtain ⟨u2,p2,c2,l2⟩ := reset entry c1 l1
  by_cases h2 : q.resets ≠ 0#64
  · rw [if_pos h2] at l2
    have ready : Found b s u2 1#64 := ⟨l2,c2.mem,c2.live,c2.out,c2.link,c2.one⟩
    exact ⟨u2,by simpa [pathTrace,h1,h2] using p1.append p2,by simpa [reference,h1,h2] using ready⟩
  rw [if_neg h2] at l2
  simp at h2
  obtain ⟨v,setup,saved,key,pos⟩ := prepare entry c2 l2
  obtain ⟨w,tail,ready⟩ := traverse entry saved key pos (fun _ h => h) entry.data.2.2.2.2.2.2
  exact ⟨w,by simpa [pathTrace,h1,h2] using p1.append (p2.append (setup.append tail)),
    by simpa [reference,h1,h2] using ready⟩

end Libp2p.ConnPending.ARM64
