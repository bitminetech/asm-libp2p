import Models.ShellUdpReadPlan

namespace Libp2p.ShellUdpRead
open ShellSockaddr (Layout)
variable {q : Request} {n : Nat} {os : Layout} {read : Service}

theorem size_bounds (h : n ≤ 2048) :
    64 ≤ size n ∧ n + 64 ≤ size n ∧ size n ≤ 2112 ∧ size n % 8 = 0 := by
  unfold size
  omega

theorem advanced (hq : Valid q) (fits : 2112 ≤ q.room) (bound : n ≤ 2048) :
    Valid (advance q n) ∧ (advance q n).room + size n = q.room := by
  have hs := size_bounds bound
  have hw := hq.whole
  simp only [Request.room, Request.cursor, advance] at fits ⊢
  exact ⟨⟨hq.header, by change (q.count + size n) % 8 = 0; omega, by simp only [Request.cursor]; omega,
    hq.limit,hq.slot,hq.live⟩,by omega⟩

theorem planned (os : Layout) (legal : Permitted read) (n : Nat) (valid : Valid q)
    (fuel : q.room / 64 ≤ n) : Plan os read q (collect os read n q) := by
  induction n generalizing q with
  | zero => exact .full (by omega)
  | succ n ih =>
    rw [collect]
    split
    · exact .full ‹_›
    · have space : 2112 ≤ q.room := by omega
      have bound := legal q.cursor
      dsimp only
      split
      · exact .stop space rfl bound ‹_›
      · have h := advanced valid space bound
        have hs := size_bounds bound
        exact .next space rfl bound ‹_› (ih h.1 (by omega))

theorem Plan.bounds {d : Drain} (h : Plan os read q d) (valid : Valid q) :
    Footprint q d := by
  induction h with
  | full => exact ⟨valid,rfl,rfl,rfl,rfl,(Nat.le_refl _),Nat.zero_le _⟩
  | stop space _ _ _ => exact ⟨valid,rfl,rfl,rfl,rfl,(Nat.le_refl _),by simp only [attempts]; omega⟩
  | next space _ bound _ _ ih =>
    have step := advanced valid space bound
    have hs := size_bounds bound
    obtain ⟨v,e,o,i,s,c,b⟩ := ih step.1
    exact ⟨v,e,o,i,s,Nat.le_trans (Nat.le_add_right _ _) c,by simp only [attempts]; omega⟩

theorem accounting (os : Layout) (valid : Valid q) (legal : Permitted read) :
    Plan os read q (reference os q read) ∧ Footprint q (reference os q read) := by
  have h := planned os legal (q.room / 64) valid (Nat.le_refl _)
  exact ⟨h,h.bounds valid⟩

theorem sameSchedule (os : Layout) (q : Request) {other : Service}
    (pub : ∀ c, (read c).shape = (other c).shape) :
    schedule (reference os q read) = schedule (reference os q other) := by
  suffices aux : ∀ n q, schedule (collect os read n q) = schedule (collect os other n q) from aux _ _
  intro n
  induction n with
  | zero => intro q; rfl
  | succ n ih =>
    intro q
    have h := pub q.cursor
    have len : (read q.cursor).bytes.length = (other q.cursor).bytes.length := congrArg Prod.fst h
    have addr : (read q.cursor).sender = (other q.cursor).sender := congrArg Prod.snd h
    simp only [collect,senderAddress,addr,len]
    split
    · rfl
    · split <;> simp only [schedule,h,ih]

end Libp2p.ShellUdpRead
