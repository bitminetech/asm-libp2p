import Requirements.StreamNewX86_64Equal
import Proofs.StreamNewX86_64Verify
namespace Libp2p.StreamNew.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)

theorem slotUnique {w : AllocSlot.X86_64.Rights} {stop : Val} {xs ys : List Observation}
    (h : AllocSlot.X86_64.FirstReturn w b stop s xs t)
    (g : AllocSlot.X86_64.FirstReturn w b stop s ys u) : t = u := by
  induction h generalizing u ys with
  | done _ pc =>
    cases g with
    | done => rfl
    | next _ before _ _ _ _ _ => exact False.elim (before pc)
  | next _ before _ fetch _ _ _ ih =>
    cases g with
    | done _ pc => exact False.elim (before pc)
    | next _ _ _ fetch' _ _ tail =>
      rw [← Option.some.inj (fetch.symm.trans fetch')] at tail
      exact ih tail

theorem unique (a : Run r b s t q) (d : Run r b s u q) : t = u := by
  obtain ⟨_,_,_,_,_,x,y,z,v,ret⟩ := a
  obtain ⟨_,_,_,_,_,x',y',z',v',r'⟩ := d
  cases slotUnique x x'
  cases segment_unique y y' rfl
  have h := show ∀ {i j k : Cpu},
      (if slot q = 0 then i = j else Part r b s q publishPath i j) →
      (if slot q = 0 then i = k else Part r b s q publishPath i k) → j = k from by
    intro i j k l m
    split at l
    next eq => rw [if_pos eq] at m; exact l.symm.trans m
    next eq => rw [if_neg eq] at m; exact segment_unique l m rfl
  cases h z z'
  have h := show ∀ {i j k : Cpu},
      (if slot q = 0 ∨ q.head = -1 then i = j else Part r b s q backPath i j) →
      (if slot q = 0 ∨ q.head = -1 then i = k else Part r b s q backPath i k) → j = k from by
    intro i j k l m
    split at l
    next eq => rw [if_pos eq] at m; exact l.symm.trans m
    next eq => rw [if_neg eq] at m; exact segment_unique l m rfl
  cases h v v'
  exact segment_unique ret r' rfl

theorem bound (e : Boundary r b s q) : cost b s q ≤ 1350 + 11*q.table.heads.length := by
  have a : (lookupTrace b s q).length ≤ 11*q.table.heads.length + 1270 :=
    (AllocSlot.X86_64.equal.termination _ _ _ _ e.slotEntry).choose_spec.2.1
  have st : (stages q).length ≤ 69 := by
    simp only [stages,List.length_append]
    repeat
      first | decide | split
  unfold cost
  omega

end Libp2p.StreamNew.X86_64
