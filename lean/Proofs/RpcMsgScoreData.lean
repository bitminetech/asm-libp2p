import Proofs.RpcMsgFree

namespace Libp2p.RpcMsg
open Arm64
set_option maxHeartbeats 3000000
variable {a : Args} {f : Fields} {m t : Memory} {frame : Word}

private theorem hitUsed (q : TopicFind.Request) (es : List TopicFind.Entry) (i : Nat)
    (rows : TopicFind.TableAt m.read64 m.read8 (a.topic i) es)
    (bound : i+es.length ≤ 4096) (hit : TopicFind.lookup q i es ≠ -1) :
    m.read64 (a.topic (TopicFind.lookup q i es).toNat) = 1 := by
  induction es generalizing i with
  | nil => exact False.elim (hit rfl)
  | cons e es ih =>
    rw [List.length_cons] at bound
    rw [TopicFind.TableAt] at rows
    rw [TopicFind.lookup] at hit ⊢
    split
    · rename_i nameEq
      have used : e.used = true := by
        cases h : e.used
        · simp [TopicFind.Entry.name,h,TopicFind.name,TopicFind.tag] at nameEq
        · rfl
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),rows.2.1,if_pos used]
      rfl
    · rename_i ne
      rw [if_neg ne] at hit
      apply ih (i+1) _ (by omega) hit
      simpa [Args.topic,Nat.add_mul,word,BitVec.ofNat_add,BitVec.add_assoc] using rows.2.2.2

theorem scoreValid (g : Geometry a) {i : Nat} (hi : i < a.q.entries.length) :
    ScoreInvalid.Valid (score a.q i) :=
  ⟨g.small,g.topics,g.grid,g.tables,g.peer,hi⟩

theorem scoreCell (g : Geometry a) {i : Nat} (hi : i < a.q.entries.length) :
    a.editWord (ScoreInvalid.cell a.state (score a.q i)) := by
  have sub := g.subscriptions
  rw [Nat.add_mul,Nat.one_mul] at sub
  have addr : ScoreInvalid.cell a.state (score a.q i) =
      a.state+word ((a.q.peer*a.q.entries.length+i)*64+a.q.subscriptions+48) := by
    simp [ScoreInvalid.cell,score,ScoreInvalid.word,word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
  rw [addr]
  exact fun x hx => .inl (hx.slice (by omega))

theorem scoreInputs (g : Geometry a) (d : Inputs a m.read64 m.read8)
    (safe : Untouched a m t) (hit : index a.q f ≠ -1)
    (peer : t.read64 (frame+96) = word a.q.peer) (idx : t.read64 (frame+104) = index a.q f)
    (count : t.read64 (frame+112) = 1) :
    ScoreInvalid.Inputs t.read64 a.state (frame+96) (score a.q (index a.q f).toNat) := by
  let i := (index a.q f).toNat
  have hi : i < a.q.entries.length := index_limit hit
  have used : m.read64 (a.topic i) = 1 :=
    hitUsed (query a.q f) a.q.entries 0 d.rows (by simpa using g.limit) hit
  have slot : ScoreInvalid.topicSlot a.state (score a.q i) = a.topic i := by
    simp [Args.topic,ScoreInvalid.topicSlot,score,ScoreInvalid.word,word,BitVec.ofNat_add,
      BitVec.ofNat_mul,BitVec.add_comm]
  have state := safe.buffer (p:=a.state) (n:=a.extent) (by simp [Args.buffers])
  have span := g.table
  have sub := g.subscriptions
  rw [Nat.add_mul,Nat.one_mul] at sub
  have row := state.part (i:=a.q.table+i*456) (k:=16) (by omega)
  have cell := state.part (i:=(a.q.peer*a.q.entries.length+i)*64+a.q.subscriptions+48) (k:=8) (by omega)
  refine ⟨peer,?_,?_,(safe.wordAt (g.atHeader 920 (by decide))).trans d.scoring,
    (safe.wordAt (g.atHeader 1344 (by decide))).trans d.table,
    (safe.wordAt (g.atHeader 1352 (by decide))).trans d.entries,
    (safe.wordAt (g.atHeader 1360 (by decide))).trans d.subscriptions,?_,?_,?_⟩
  · simpa [score,ScoreInvalid.word,word,BitVec.add_assoc] using idx
  · simpa [BitVec.add_assoc] using count
  · rw [slot]
    exact (Unchanged.whole (fun _ hx => row _ (hx.within (by decide)))).trans used
  · rw [slot]
    exact (row.part (i:=8) (k:=8) (by decide)).whole.trans (d.topicFlags i hi)
  · apply Eq.trans _ (d.invalidCount i hi)
    simpa only [ScoreInvalid.cell,score,word,ScoreInvalid.word,BitVec.ofNat_add,BitVec.ofNat_mul,
      BitVec.add_assoc] using cell.whole

end Libp2p.RpcMsg
