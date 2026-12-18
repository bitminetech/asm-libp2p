import Requirements.QuicEmitReceipts
import Proofs.QuicEmitSchedule

namespace Libp2p.QuicEmit

variable {M : Type} {q : Request} {a : Addresses} {b back stack : Word} {wr : Writer M}

theorem updateAt (e : Edge) (rs : List Record) (m : M)
    (j : Job) (calling : e.job q = some j) (ok : e.ok q) (ready : Ready q e.cursor) :
    updated wr ⟨b,back,stack,a,q,j⟩
      (incoming wr a q (writeRecords wr a.state q m rs) e) =
      memory wr a q m (rs ++ e.work q) (e.dst q) := by
  obtain ⟨op,s⟩ := e
  cases op <;> simp only [Edge.job,Option.some.injEq,reduceCtorEq] at calling
  all_goals subst j
  all_goals simp only [Edge.work,List.append_nil]
  all_goals try rfl
  · rename_i h rest
    have fits := write_fits q s h ready.valid ok.2
    simp only [updated,Edge.dst,memory,staged,reserved,if_pos fits,incoming]

end Libp2p.QuicEmit
