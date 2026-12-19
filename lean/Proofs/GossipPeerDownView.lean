import Proofs.GossipPeerDownLayout

namespace Libp2p.GossipPeerDown

variable {a : Args} {c t x : Word} {r : Row} {rs : List Row} {m n : View}

theorem agrees.write (h : agrees a m n) {m' : View} (y v : Word)
    (ok : ∀ x, a.dataWord x → m' x = writeView m y v x) :
    agrees a m' (writeView n y v) := by
  intro x hx
  rw [ok x hx]
  simp only [writeView,h x hx]

theorem agrees.trans (h : agrees a m n) {o : View} (k : agrees a n o) :
    agrees a m o := fun x hx => (h x hx).trans (k x hx)

theorem agrees.symm (h : agrees a m n) : agrees a n m := fun x hx => (h x hx).symm

def removed (p : Profile) (c t : Word) (r : Row) (m : View) :=
  if joined r then MeshRemove.update p r.leave writeView c t m else m

theorem finish_after (p : Profile) (c t : Word) (r : Row) (m : View)
    (on : active r) : update p writeView c t r m =
      finishRow writeView c t r (removed p c t r m) := by
  simp only [update,on,if_true,removed]

structure BeforeClear (m : View) (c t : Word) (r : Row) : Prop where
  flags : m (t+8) = r.leave.departure.flags
  member : m c = GossipPeerDown.member r
  mesh : m (t+288) = GossipPeerDown.mesh r
  peers : m (t+312) = r.peers
  fanout : m (t+296) = r.fanout

set_option linter.unusedSimpArgs false in
theorem before_clear (p : Profile) (g : Geometry a) (loc : a.atRow c t r)
    (fields : Fields a m c t r) (h : agrees a n (removed p c t r m)) :
    BeforeClear n c t r := by
  have d := (g.layout _ _ _ loc).toBuffers.topicApart
  have cf := (g.layout _ _ _ loc).toBuffers.cellFits
  have tf := (g.layout _ _ _ loc).toBuffers.topicFits
  have c₀ : c ≠ t+288 := by bv_omega
  have c₈ : t+8 ≠ c := by bv_omega
  have c₉ : t+8 ≠ c+40 := by bv_omega
  have c₁ : t+312 ≠ c := by bv_omega
  have c₂ : t+312 ≠ c+40 := by bv_omega
  have c₃ : t+296 ≠ c := by bv_omega
  have c₄ : t+296 ≠ c+40 := by bv_omega
  have hc : ∀ x, rowWord c t x → n x = removed p c t r m x :=
    fun x hx => h x (Args.containsRow loc hx)
  have facts := fields.mesh.fields
  constructor
  all_goals
    rw [hc _ (by simp [rowWord,cellWord,topicWord])]
    by_cases j : joined r <;> by_cases f : ScoreMeshLeave.charge p r.leave.departure <;>
      simp only [removed, member, mesh, j, f, if_true, if_false, MeshRemove.update, MeshRemove.reference,
        ScoreMeshLeave.applyUpdate, writeView, facts.flags, facts.member,
        fields.mesh.count, fields.peers, fields.fanout, c₀,Ne.symm c₀,c₁,c₂,c₃,c₄,c₈,c₉, if_pos rfl] <;> simp_all [facts.flags, fields.mesh.count, fields.peers, fields.fanout]

structure Writes {M : Type} (a : Args) (read : M → View) (write : M → Word → Word → M) : Prop where
  atData : ∀ m y v, a.mutable y → agrees a (read (write m y v)) (writeView (read m) y v)

namespace Writes

variable {M : Type} {read : M → View} {write : M → Word → Word → M}

theorem apply (h : Writes a read write) (loc : a.atRow c t r)
    (p : Profile) {s : M} (same : agrees a (read s) m) :
    agrees a (read (MeshRemove.update p r.leave write c t s))
      (MeshRemove.update p r.leave writeView c t m) := by
  have ok (x : Word) (hx : rowWrite c t x) := Args.changing loc hx
  unfold MeshRemove.update
  apply agrees.write _ _ _ (h.atData _ _ _ (ok _ (by simp [rowWrite])))
  apply agrees.write _ _ _ (h.atData _ _ _ (ok _ (by simp [rowWrite])))
  unfold ScoreMeshLeave.applyUpdate
  split
  · exact same.write _ _ (h.atData _ _ _ (ok _ (by simp [rowWrite])))
  · exact same

theorem finish (h : Writes a read write) (loc : a.atRow c t r)
    {s : M} (same : agrees a (read s) m) :
    agrees a (read (finishRow write c t r s)) (finishRow writeView c t r m) := by
  have ok (x : Word) (hx : rowWrite c t x) := Args.changing loc hx
  have h1 := same.write (t+312) (peers r) (h.atData _ _ _ (ok _ (by simp [rowWrite])))
  have h2 := h1.write (t+296) (fanout r) (h.atData _ _ _ (ok _ (by simp [rowWrite])))
  have h3 := h2.write c 0 (h.atData _ _ _ (ok _ (by simp [rowWrite])))
  simp only [finishRow]
  split
  · exact h3.write _ _ (h.atData _ _ _ (ok _ (by simp [rowWrite])))
  · exact h3

end Writes

theorem tail_inputs (g : Geometry a) (loc : Suffix a.cell a.topic a.q.rows c t (r::rs))
    (pending : Pending a m c t (r :: rs)) (p : Profile)
    (clock : n a.time = m a.time) (cfg : n a.scoring = m a.scoring)
    (post : agrees a n (update p writeView c t r m)) :
    Pending a n (c+64) (t+456) rs := by
  apply pending.next g loc clock cfg
  intro x hx outside
  exact (post _ hx).trans (update_other p r m outside)

end Libp2p.GossipPeerDown
