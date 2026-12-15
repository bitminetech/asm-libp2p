import Requirements.PeerTopic

namespace Libp2p.PeerTopic

variable {q : Request}

theorem lengthEq (q : Request) : q.action.length = size q := by
  unfold ShellEvent.Request.length Request.action size
  dsimp
  omega

theorem statusEq (q : Request) : status q = if fits q then 0 else 1 := by
  unfold status ActionReserve.status ShellEvent.status ShellEvent.Fits
  simp only [lengthEq]
  rfl

theorem outcome (q : Request) : Outcome q := by
  refine ⟨lengthEq q,by simp [statusEq],?_⟩
  unfold size
  omega

theorem mask (v : Valid q) :
    (word q.n + 47) &&& 0xfffffffffffffff8 = word (size q) := by
  have eq : ∀ i : Fin 257, (word i.val + 47) &&& 0xfffffffffffffff8 =
      word (40 + (i.val + 7) / 8 * 8) := by decide +kernel
  exact eq ⟨q.n,Nat.lt_succ_of_le v.name⟩

theorem roomEq (v : Valid q) : word q.extent - (word q.offset + word q.count) = word (room q) := by
  have h : cursor q ≤ q.extent := v.within
  rw [show word q.offset + word q.count = word (cursor q) from (BitVec.ofNat_add ..).symm]
  unfold room word
  have eq : BitVec.ofNat 64 (q.extent - cursor q) + word (cursor q) = word q.extent := by
    unfold word; rw [←BitVec.ofNat_add,Nat.sub_add_cancel h]
  exact (congrArg (· - word (cursor q)) eq.symm).trans (BitVec.add_sub_cancel _ _)

theorem enough (v : Valid q) : ¬word (room q) < word (size q) ↔ fits q := by
  have n := v.name
  have lim := v.sizeFits
  have h : size q < 2^64 := by unfold size; omega
  have r : room q < 2^64 := by unfold room; omega
  simp [fits,word,BitVec.lt_def,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt r]

theorem counted (q : Request) : word q.count + word (size q) = word (q.count + size q) :=
  (BitVec.ofNat_add ..).symm

theorem destination (p : Word) (q : Request) :
    p + (word q.offset + word q.count) = dest p q := by
  rw [dest,cursor,word,BitVec.ofNat_add]

end Libp2p.PeerTopic
