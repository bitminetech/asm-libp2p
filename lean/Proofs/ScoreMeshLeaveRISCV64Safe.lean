import Proofs.ScoreMeshLeaveRISCV64Start
import Proofs.ScoreMeshLeaveRISCV64Disabled
import Proofs.ScoreMeshLeaveRISCV64Empty
import Proofs.ScoreMeshLeaveRISCV64Absent
import Proofs.ScoreMeshLeaveRISCV64Outside
import Proofs.ScoreMeshLeaveRISCV64Young
import Proofs.ScoreMeshLeaveRISCV64Test
import Proofs.ScoreMeshLeaveRISCV64SetUp
import Proofs.ScoreMeshLeaveRISCV64Arguments
import Proofs.ScoreMeshLeaveRISCV64BadFirst
import Proofs.ScoreMeshLeaveRISCV64BadSecond
import Proofs.ScoreMeshLeaveRISCV64Zeros
import Proofs.ScoreMeshLeaveRISCV64OppositeNo
import Proofs.ScoreMeshLeaveRISCV64OppositeYes
import Proofs.ScoreMeshLeaveRISCV64PlusNo
import Proofs.ScoreMeshLeaveRISCV64PlusYes
import Proofs.ScoreMeshLeaveRISCV64MinusNo
import Proofs.ScoreMeshLeaveRISCV64MinusYes
import Proofs.ScoreMeshLeaveRISCV64Reload
import Proofs.ScoreMeshLeaveRISCV64WriteBack
import Proofs.ScoreMeshLeaveRISCV64Invalid
import Proofs.ScoreMeshLeaveRISCV64FirstPass
import Proofs.ScoreMeshLeaveRISCV64LastPass
import Proofs.ScoreMeshLeaveRISCV64Restore

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}
structure Bounded (c : Call) (n : Nat) (xs : Events) : Prop where
  length : xs.length ≤ n
  safe : Safe c xs

theorem Bounded.append {a b : Nat} {xs ys : Events} (l : Bounded c a xs)
    (r : Bounded c b ys) : Bounded c (a+b) (xs++ys) := by
  refine ⟨by rw [List.length_append];exact Nat.add_le_add l.length r.length,?_⟩
  intro event member
  exact (List.mem_append.mp member).elim (l.safe event) (r.safe event)

theorem Bounded.weaken {a b : Nat} {xs : Events} (l : Bounded c a xs) (h : a ≤ b) :
    Bounded c b xs := ⟨Nat.le_trans l.length h,l.safe⟩

theorem safeEvent {xs : Events} (safe : Safe c xs) (i : Fin 159) :
    Safe c (event c.base i :: xs) := by
  intro o h
  rcases List.mem_cons.mp h with rfl|h
  · intro a n;exact fun bad => nomatch bad
  exact safe _ h

theorem dataEvent {xs : Events} (i : Fin 159) (a : Address) (h : c.readable a 8)
    (safe : Safe c xs) : Safe c (event c.base i (some (a,8)) :: xs) := by
  intro o mem
  rcases List.mem_cons.mp mem with rfl|mem
  · intro b n eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact h
  exact safe _ mem

theorem emptySafe (c : Call) : Safe c [] := by intro _ mem;cases mem

theorem visitsBound (c : Call) {path : List Nat} (lim : path.length ≤ 395) :
    Bounded c 395 (visits c path) := by
  refine ⟨by simpa [visits] using lim,?_⟩
  intro o h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  intro a n;exact fun bad => nomatch bad

theorem guardDisabledTraceBound (c : Call) : Bounded c 2 (guardDisabledTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 2 (c.scoring) (⟨rfl,.inl (.inl rfl)⟩)
    (safeEvent (emptySafe c) 3))⟩

theorem guardEmptyTraceBound (c : Call) : Bounded c 4 (guardEmptyTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 2 (c.scoring) (⟨rfl,.inl (.inl rfl)⟩)
    (safeEvent (dataEvent 4 (c.topic) (⟨rfl,.inl (.inr (.inl rfl))⟩)
    (safeEvent (emptySafe c) 5)) 3))⟩

theorem guardAbsentTraceBound (c : Call) : Bounded c 7 (guardAbsentTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 2 (c.scoring) (⟨rfl,.inl (.inl rfl)⟩)
    (safeEvent (dataEvent 4 (c.topic) (⟨rfl,.inl (.inr (.inl rfl))⟩)
    (safeEvent (dataEvent 6 (c.topic+8) (⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩)
    (safeEvent (safeEvent (emptySafe c) 8) 7)) 5)) 3))⟩

theorem guardOutsideTraceBound (c : Call) : Bounded c 10 (guardOutsideTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 2 (c.scoring) (⟨rfl,.inl (.inl rfl)⟩)
    (safeEvent (dataEvent 4 (c.topic) (⟨rfl,.inl (.inr (.inl rfl))⟩)
    (safeEvent (dataEvent 6 (c.topic+8) (⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩)
    (safeEvent (safeEvent (dataEvent 9 (c.cell) (⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩)
    (safeEvent (safeEvent (emptySafe c) 11) 10)) 8) 7)) 5)) 3))⟩

theorem guardYoungTraceBound (c : Call) : Bounded c 15 (guardYoungTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 2 (c.scoring) (⟨rfl,.inl (.inl rfl)⟩)
    (safeEvent (dataEvent 4 (c.topic) (⟨rfl,.inl (.inr (.inl rfl))⟩)
    (safeEvent (dataEvent 6 (c.topic+8) (⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩)
    (safeEvent (safeEvent (dataEvent 9 (c.cell) (⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩)
    (safeEvent (safeEvent (dataEvent 12 (c.time) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inl rfl)))))⟩)
    (dataEvent 13 (c.cell+8) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
    (safeEvent (dataEvent 15 (c.topic+408) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
    (safeEvent (emptySafe c) 16)) 14))) 11) 10)) 8) 7)) 5)) 3))⟩

theorem guardTestTraceBound (c : Call) : Bounded c 17 (guardTestTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 2 (c.scoring) (⟨rfl,.inl (.inl rfl)⟩)
    (safeEvent (dataEvent 4 (c.topic) (⟨rfl,.inl (.inr (.inl rfl))⟩)
    (safeEvent (dataEvent 6 (c.topic+8) (⟨rfl,.inl (.inr (.inr (.inl rfl)))⟩)
    (safeEvent (safeEvent (dataEvent 9 (c.cell) (⟨rfl,.inl (.inr (.inr (.inr (.inl rfl))))⟩)
    (safeEvent (safeEvent (dataEvent 12 (c.time) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inl rfl)))))⟩)
    (dataEvent 13 (c.cell+8) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))⟩)
    (safeEvent (dataEvent 15 (c.topic+408) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))⟩)
    (safeEvent (dataEvent 17 (c.cell+32) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))⟩)
    (dataEvent 18 (c.topic+392) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))⟩)
    (emptySafe c))) 16)) 14))) 11) 10)) 8) 7)) 5)) 3))⟩

theorem setUpTraceBound (c : Call) : Bounded c 5 (setUpTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 35 (c.frame+24) (canRead (.inl (.inr (.inr (.inr (.inl rfl))))))
    (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 39) 38) 37) 36))⟩

theorem argumentsTraceBound (c : Call) : Bounded c 6 (argumentsTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 139 (c.frame) (canRead (.inl (.inl rfl)))
    (dataEvent 140 (c.frame+8) (canRead (.inl (.inr (.inl rfl))))
    (dataEvent 141 (c.frame+16) (canRead (.inl (.inr (.inr (.inl rfl)))))
    (safeEvent (safeEvent (safeEvent (emptySafe c) 144) 143) 142))))⟩

theorem cmpBadFirstTraceBound (c : Call) : Bounded c 5 (cmpBadFirstTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 23) 22) 21) 20) 19)⟩

theorem cmpBadSecondTraceBound (c : Call) : Bounded c 6 (cmpBadSecondTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 24) 23) 22) 21) 20) 19)⟩

theorem cmpZerosTraceBound (c : Call) : Bounded c 8 (cmpZerosTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 26) 25) 24) 23) 22) 21) 20) 19)⟩

theorem cmpOppositeNoTraceBound (c : Call) : Bounded c 11 (cmpOppositeNoTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 34) 28) 27) 26) 25) 24) 23) 22) 21) 20) 19)⟩

theorem cmpOppositeYesTraceBound (c : Call) : Bounded c 11 (cmpOppositeYesTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 34) 28) 27) 26) 25) 24) 23) 22) 21) 20) 19)⟩

theorem cmpPlusNoTraceBound (c : Call) : Bounded c 12 (cmpPlusNoTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 30) 29) 28) 27) 26) 25) 24) 23) 22) 21) 20) 19)⟩

theorem cmpPlusYesTraceBound (c : Call) : Bounded c 13 (cmpPlusYesTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 31) 30) 29) 28) 27) 26) 25) 24) 23) 22) 21) 20) 19)⟩

theorem cmpMinusNoTraceBound (c : Call) : Bounded c 12 (cmpMinusNoTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 32) 29) 28) 27) 26) 25) 24) 23) 22) 21) 20) 19)⟩

theorem cmpMinusYesTraceBound (c : Call) : Bounded c 13 (cmpMinusYesTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (safeEvent (emptySafe c) 33) 32) 29) 28) 27) 26) 25) 24) 23) 22) 21) 20) 19)⟩

theorem reloadTraceBound (c : Call) : Bounded c 5 (reloadTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 146 (c.frame+24) (canRead (.inl (.inr (.inr (.inr (.inl rfl))))))
    (dataEvent 147 (c.frame) (canRead (.inl (.inl rfl)))
    (dataEvent 148 (c.cell+40) (⟨rfl,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (rfl))))))))))⟩)
    (safeEvent (safeEvent (emptySafe c) 150) 149))))⟩

theorem writeBackTraceBound (c : Call) : Bounded c 2 (writeBackTrace c) :=
  ⟨Nat.le_refl _,(dataEvent 151 (c.cell+40) (canRead (.inr rfl))
    (safeEvent (emptySafe c) 152))⟩

theorem invalidTraceBound (c : Call) : Bounded c 1 (invalidTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (emptySafe c) 153)⟩

theorem firstPassTraceBound (c : Call) : Bounded c 1 (firstPassTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (emptySafe c) 138)⟩

theorem lastPassTraceBound (c : Call) : Bounded c 1 (lastPassTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (emptySafe c) 138)⟩

theorem restoreTraceBound (c : Call) : Bounded c 2 (restoreTrace c) :=
  ⟨Nat.le_refl _,(safeEvent (dataEvent 156 (c.frame+40) (canRead (.inl (.inr (.inr (.inr (.inr (rfl)))))))
    (emptySafe c)) 155)⟩

theorem prologueBound (c : Call) : Bounded c 2 (prologue c) :=
  ⟨Nat.le_refl _,(safeEvent (dataEvent 1 (c.frame+40) (canRead (.inl (.inr (.inr (.inr (.inr (rfl)))))))
    (emptySafe c)) 0)⟩

theorem epilogueBound (c : Call) : Bounded c 4 (epilogue c) :=
  ⟨Nat.le_refl _,(safeEvent (dataEvent 156 (c.frame+40) (canRead (.inl (.inr (.inr (.inr (.inr (rfl)))))))
    (safeEvent (safeEvent (emptySafe c) 158) 157)) 155)⟩

end Libp2p.ScoreMeshLeave.RISCV64
