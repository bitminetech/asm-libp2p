import Requirements.GossipPeerDownView

namespace Libp2p.GossipPeerDown

variable {a : Args} {c t d u x : Word} {r : Row} {rs : List Row} {m n : View}

theorem Suffix.trans {l : List Row} {e f : Word} {tail : List Row}
    (h : Suffix c t rs d u l) (g : Suffix d u l e f tail) :
    Suffix c t rs e f tail := by
  induction h with
  | here => exact g
  | later r _ ih => exact .later r (ih g)

theorem Suffix.next (h : Suffix a.cell a.topic a.q.rows c t (r :: rs)) :
    Suffix a.cell a.topic a.q.rows (c+64) (t+456) rs :=
  h.trans (.later r (.here _ _ _))

theorem Suffix.short (h : Suffix a.cell a.topic a.q.rows c t rs) (g : Geometry a) :
    rs.length < 2^64 := by
  have aux {i j k l : Word} {xs ys : List Row} (s : Suffix i j xs k l ys) :
      ys.length ≤ xs.length := by
    induction s with
    | here => exact Nat.le_refl _
    | later _ _ ih => exact Nat.le.step ih
  exact Nat.lt_of_le_of_lt (aux h) g.countFits

theorem remainingCount (h : Suffix a.cell a.topic a.q.rows c t (r :: rs)) (g : Geometry a) :
    word (r :: rs).length ≠ 0 ∧ word (r :: rs).length - 1 = word rs.length := by
  have length := h.short g
  constructor
  · intro eq
    have z := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt length] at z
    simp at z
  · simp [word, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem Args.containsRow (atR : a.atRow c t r) (hx : rowWord c t x) : a.dataWord x :=
  .inr (.inr (.inr ⟨c,t,r,atR,hx⟩))

theorem Args.changing (atR : a.atRow c t r) (hx : rowWrite c t x) : a.mutable x :=
  .inr ⟨c,t,r,atR,hx⟩

theorem changeData (h : a.mutable x) : a.dataWord x := by
  rcases h with h|⟨c,t,r,atR,h⟩
  · exact .inr (.inr (.inl h))
  · apply Args.containsRow atR
    unfold rowWord cellWord topicWord
    rcases h with h|h|h|h|h|h <;> simp [h]

theorem drop_spec (a : Args) (m : View) (x : Word) [Decidable (a.promise x)] :
    drop a m x = if a.promise x then PromiseDropPeer.afterDeparture a.q.peer (m x) else m x := by
  have iff : ((List.range PromiseDropPeer.capacity).any
      (fun i => PromiseDropPeer.record a.table i == x)) = true ↔ a.promise x := by
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq, Args.promise]
    exact exists_congr fun i => and_congr_right fun _ => eq_comm
  simp only [drop, iff]

theorem Fields.keep (h : Fields a m c t r)
    (clock : n a.time = m a.time) (cfg : n a.scoring = m a.scoring)
    (same : ∀ x, rowWord c t x → n x = m x) : Fields a n c t r := by
  have H := h.mesh.fields
  refine ⟨⟨⟨cfg.trans H.scoringValue, ?_, ?_, ?_, clock.trans H.now, ?_, ?_, ?_, ?_, ?_⟩,
    ?_⟩, ?_, ?_⟩
  all_goals
    refine (same _ ?_).trans ?_
    · simp [rowWord, cellWord, topicWord]
    · first | exact H.used | exact H.flags | exact H.member | exact H.graft |
        exact H.activation | exact H.deliveries | exact H.threshold | exact H.failure |
        exact h.mesh.count | exact h.peers | exact h.fanout

theorem Pending.keep (h : Pending a m c t rs) (clock : n a.time = m a.time)
    (cfg : n a.scoring = m a.scoring)
    (same : ∀ d u z zs, Suffix c t rs d u (z :: zs) →
      ∀ x, rowWord d u x → n x = m x) : Pending a n c t rs := by
  intro d u z zs suf
  exact (h d u z zs suf).keep clock cfg (same d u z zs suf)

theorem drop_preserves (g : Geometry a) (h : Inputs a m)
    (clock : n a.time = m a.time) (cfg : n a.scoring = m a.scoring)
    (out : agrees a n (drop a m)) : Pending a n a.cell a.topic a.q.rows := by
  classical
  apply h.rows.keep clock cfg
  intro c t r rs loc x hx
  have occ : a.atRow c t r := ⟨rs,loc⟩
  rw [out x (Args.containsRow occ hx),drop_spec,if_neg (g.apart c t r occ x hx).2]

theorem update_other (p : Profile) (r : Row) (m : View)
    (out : ¬rowWrite c t x) : update p writeView c t r m x = m x := by
  simp only [rowWrite,not_or] at out
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := out
  unfold update finishRow MeshRemove.update ScoreMeshLeave.applyUpdate
  by_cases activeNow : active r <;> by_cases leave : joined r <;>
    by_cases release : released r <;> by_cases charge : ScoreMeshLeave.charge p r.leave.departure <;>
    simp only [activeNow,leave,release,charge,if_true,if_false,writeView,h₀,h₁,h₂,h₃,h₄,h₅]

theorem Pending.next (h : Pending a m c t (r :: rs)) (g : Geometry a)
    (loc : Suffix a.cell a.topic a.q.rows c t (r :: rs))
    (clock : n a.time = m a.time) (cfg : n a.scoring = m a.scoring)
    (out : ∀ x, a.dataWord x → ¬rowWrite c t x → n x = m x) :
    Pending a n (c+64) (t+456) rs := by
  intro d u z zs suf
  apply (h d u z zs (.later r suf)).keep clock cfg
  intro x hx
  exact out x (Args.containsRow (r:=z) ⟨zs,loc.next.trans suf⟩ hx)
    (fun w => g.separate c t r rs loc d u z zs suf x w hx)

end Libp2p.GossipPeerDown
