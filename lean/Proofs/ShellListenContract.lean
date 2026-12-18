import Models.ShellListenContract

namespace Libp2p.ShellListen

theorem accounting (os : Layout) {q : Request} (h : Valid q) (d : Response) :
    Bounded os q d ∧ Effects os q d := by
  have hi := h.bound
  by_cases full : 4 ≤ q.count
  · simp [Bounded,Effects,reference,full,resultWords,failure,newCount,hi]
  · cases d <;> simp [Bounded,Effects,reference,full,resultWords,failure,newCount,hi] <;>
      intros <;> omega

theorem schedule (q : Request) : Schedule q := by
  intro p eq same d
  cases d <;> simp [attempted,eq,options,same]

theorem limited (q : Request) : OptionBound q := by
  intro d
  by_cases full : 4 ≤ q.count
  · simp [attempted,full]
  · cases d <;> simp [attempted,options,full] <;> split <;> decide

end Libp2p.ShellListen
