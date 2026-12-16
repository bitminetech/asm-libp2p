import Proofs.YamuxStreamX86_64Calls
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


def Same (s : Cpu) (m n : Mem) :=
  ∀ y, ¬scratch s y → Mem.read m y = Mem.read n y

def Before (s : Cpu) (m n : Mem) :=
  ∀ y, ¬scratch s y → ¬Region (out s) 8 y → Mem.read m y = Mem.read n y

theorem sameStore (p v y : Word) (h : Mem.read m y = Mem.read n y ∨ Region p 8 y) :
    Mem.read (write m p v) y = Mem.read (write n p v) y := by

  change (m.writeN p v 8).read y = (n.writeN p v 8).read y
  by_cases yes : Region p 8 y
  · obtain ⟨j,hj,rfl⟩ := yes
    exact (VarintLength.X86_64.read_written_byte m p v 8 j hj (by decide)).trans
      (VarintLength.X86_64.read_written_byte n p v 8 j hj (by decide)).symm
  have z (x : Mem) : (x.writeN p v 8).read y = x.read y :=
    VarintLength.X86_64.writeN_outside x p y v 8 (fun j hj he => yes ⟨j,hj,he⟩)
  exact (z m).trans ((h.resolve_right yes).trans (z n).symm)

theorem Same.short (h : Same s m n) (p v : Word) :
    Same s (m.writeSize .d p v) (n.writeSize .d p v) := by
  intro y hy
  by_cases yes : Region p 4 y
  · obtain ⟨j,hj,rfl⟩ := yes
    exact (VarintLength.X86_64.read_written_byte m p v 4 j hj (by decide)).trans
      (VarintLength.X86_64.read_written_byte n p v 4 j hj (by decide)).symm
  have z (x : Mem) : (x.writeSize .d p v).read y = x.read y :=
    VarintLength.X86_64.writeN_outside x p y v 4 (fun j hj he => yes ⟨j,hj,he⟩)
  exact (z m).trans ((h y hy).trans (z n).symm)

theorem Same.put (h : Same s m n) (p v : Word) :
    Same s (write m p v) (write n p v) :=
  fun y hy => sameStore _ _ _ (.inl (h y hy))

theorem Before.put (h : Before s m n) (p v : Word) :
    Before s (write m p v) (write n p v) :=
  fun y hy ho => sameStore _ _ _ (.inl (h y hy ho))

theorem Before.publish (h : Before s m n) (v : Word) :
    Same s (write m (out s) v) (write n (out s) v) := by
  intro y hy
  by_cases ho : Region (out s) 8 y
  · exact sameStore _ _ _ (.inr ho)
  exact sameStore _ _ _ (.inl (h y hy ho))

theorem Before.clear (h : Before s m n) (row : Word) (k : Nat) :
    Before s (AllocSlot.clear write row m k) (AllocSlot.clear write row n k) := by
  induction k generalizing m n row with
  | zero => exact h
  | succ k ih => exact ih (h.put _ _) _

theorem Before.reserve (h : Before s m n) (p : Word) (u : AllocSlot.Request) :
    Same s (AllocSlot.reference write p (out s) u m) (AllocSlot.reference write p (out s) u n) := by
  unfold AllocSlot.reference
  split
  · exact h.publish _
  · exact ((h.put _ _).clear _ _).publish _

theorem Before.create (h : Before s m n) (p : Word) (u : StreamNew.Request) :
    Same s (StreamNew.reference write p (out s) u m) (StreamNew.reference write p (out s) u n) := by
  have eq := h.reserve p u.table
  unfold StreamNew.reference
  split
  · exact eq
  · unfold StreamNew.link StreamNew.populate
    simp only
    split
    · iterate 12 apply Same.put
      exact eq
    · iterate 13 apply Same.put
      exact eq

theorem Same.queue (h : Same s m n) (p : Word) (u : Request) :
    Same s (enqueue write (fun m p x => m.writeSize .d p (x.setWidth 64)) p u m) (enqueue write (fun m p x => m.writeSize .d p (x.setWidth 64)) p u n) := by
  unfold enqueue
  split
  · exact (h.short _ _).put _ _
  · exact h

theorem Before.move (h : Before s m s.mem) (g : Stable (scratch s) m n) :
    Before s n s.mem := by
  intro y hy ho
  refine Eq.trans ?_ (h y hy ho)
  exact g y hy

theorem Before.output (h : Before s m s.mem) (v : Word) :
    Before s (write m (out s) v) s.mem := by
  have st : Stable (Region (out s) 8) m (write m (out s) v) :=
    wrote (self _ _) (fun _ x => x)
  intro y hy ho
  refine Eq.trans ?_ (h y hy ho)
  exact st y ho

theorem Before.stack (h : Before s m s.mem) (p v : Word)
    (fit : ∀ y, Region p 8 y → scratch s y) :
    Before s (write m p v) s.mem :=
  h.move (wrote (self _ _) fit)

theorem initialBefore (b : Word) (s : Cpu) (q : Request) :
    Before s (initial b s q) s.mem := by
  have start : Before s s.mem s.mem := fun _ _ _ => rfl
  have ready := start.move (weaken (pre4 s q) (fun _ g => .inl g))
  exact ready.stack _ _ (fun _ g => .inr (.inl g))

theorem foundBefore (b : Word) (s : Cpu) (q : Request) :
    Before s (found b s q) s.mem :=
  (initialBefore b s q).output _

theorem againBefore (b : Word) (s : Cpu) (q : Request) :
    Before s (again b s q) s.mem := by
  apply Before.stack _ _ _ (fun _ g => .inr (.inl g))
  apply Before.stack _ _ _ (fun _ g => .inl (sub 40 (by decide) g))
  exact foundBefore b s q

theorem creatingBefore (b : Word) (s : Cpu) (q : Request) :
    Before s (creating b s q) s.mem := by
  apply Before.stack _ _ _ (fun _ g => .inr (.inl g))
  apply Before.stack _ _ _ (fun _ g => .inl (sub 24 (by decide) g))
  apply Before.stack _ _ _ (fun _ g => .inl (sub 56 (by decide) g))
  exact foundBefore b s q

end Libp2p.YamuxStream.X86_64
