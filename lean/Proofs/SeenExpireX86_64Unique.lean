import Proofs.SeenExpireX86_64Loop
namespace Libp2p.SeenExpire.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



variable {m n : Mem} {x : Row} {xs : List Row}

theorem loopUnique {c : Config} {a0 : Cpu}
    (h : Loop r b s c xs a0 t) (g : Loop r b s c xs a0 u) : t = u := by
  induction xs generalizing a0 with
  | nil =>
    rw [Loop] at h g
    obtain ⟨a,f,l⟩ := h
    obtain ⟨a',f',l'⟩ := g
    cases segment_unique f f' rfl
    exact segment_unique l l' rfl
  | cons x xs ih =>
    rw [Loop] at h g
    obtain ⟨a,w,f,k,l⟩ := h
    obtain ⟨a',w',f',k',l'⟩ := g
    cases segment_unique f f' rfl
    cases segment_unique k k' rfl
    split at l
    · rename_i test
      rw [if_pos test] at l'
      obtain ⟨d,y,z,i,j,_,back,tail⟩ := l
      obtain ⟨d',y',z',i',j',_,back',tail'⟩ := l'
      cases segment_unique i i' rfl
      cases SeenDropTail.X86_64.unique j j'
      cases segment_unique back back' rfl
      exact ih tail tail'
    · rename_i test
      rw [if_neg test] at l'
      exact segment_unique l l' rfl

theorem unique (h : Run r b s t q) (g : Run r b s u q) : t = u := by
  obtain ⟨a,f,l⟩ := h
  obtain ⟨a',f',l'⟩ := g
  cases segment_unique f f' rfl
  exact loopUnique l l'

theorem bound (e : Boundary r b s q) :
    (events b s q).length ≤ 16 + (32 + 1000*(2*q.cfg.capacity))*q.rows.length := by
  have aux (xs : List Row) (v : ValidRows q.cfg xs) :
      (schedule b s q.cfg xs).length ≤ 10 + (32 + 1000*(2*q.cfg.capacity))*xs.length := by
    induction xs with
    | nil => simp [schedule,inspectCount,epilogue]
    | cons x xs ih =>
      rw [ValidRows] at v
      rw [schedule,List.length_cons,Nat.mul_succ]
      by_cases test : expired q.cfg x = true
      · have st := (v.2 test).1
        have step := ih (v.2 test).2
        have slots : x.del.slots = 2*q.cfg.capacity := v.1.slots
        have bd := IdxDel.X86_64.traceBound (b+48672+15) s.regs.rdi s.regs.rsi s.regs.rdx (frame s) st
        change (IdxDel.X86_64.events (b+48672+15) (nested s) x.del).length ≤ 1000*x.del.slots at bd
        simp only [if_pos test,SeenDropTail.X86_64.events,SeenDropTail.X86_64.prologue,dropRequest,
          Nat.succ_ne_zero,if_false,inspectCount,inspectTime,invoke,List.length_append,List.length_cons,
          List.length_nil]
        omega
      · simp only [if_neg test,inspectCount,inspectTime,epilogue,List.length_append,List.length_cons,
          List.length_nil]
        omega
  have bd := aux q.rows e.valid.rows
  simp only [events,initial,List.length_append,List.length_cons,List.length_nil]
  omega


end Libp2p.SeenExpire.X86_64
