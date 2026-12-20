import Models.PeerScoreRISCV64ABI
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



open Binary64
open Sail.ConcurrencyInterfaceV1

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl


def Keeps (f : File) (m : SailM Binary64.Result) : Prop :=
  ∀ s t v, m.run s = .ok v t → Preserved f v.2

private theorem thenKeeps {α : Type} (m : SailM α) (k : α → SailM Binary64.Result)
    (h : ∀ x, Keeps f (k x)) : Keeps f (m >>= k) := by
  intro s t v e
  rw [run_bind] at e
  cases q : m.run s with
  | error => rw [q] at e; cases e
  | ok x u => rw [q] at e; exact h x u t v e

private theorem unchanged (v : ExecutionResult) : Keeps f (pure (v,f)) := by
  intro s t w e
  rw [run_pure] at e
  cases e
  exact fun _ _ => rfl

private theorem writes {r : BitVec 5} (hr : scratch r = true) (v : Word) :
    Keeps f (commit f (.Fregidx r) v) := by
  unfold commit
  apply thenKeeps
  intro _ s t w e
  rw [run_pure] at e
  cases e
  intro j hj
  have apart : j ≠ r := by rintro rfl; simp [hr] at hj
  simp only [write,if_neg apart]

theorem loadKeeps (n a) {r : BitVec 5} (hr : scratch r = true) :
    Keeps f (loadD f n a (.Fregidx r)) := by
  unfold loadD
  apply thenKeeps
  intro x
  cases x
  · exact writes hr _
  · exact unchanged _

theorem storeKeeps (n a b) : Keeps f (storeD f n a b) := by
  unfold storeD
  apply thenKeeps
  intro x
  split <;> exact unchanged _

theorem moveKeeps (a) {r : BitVec 5} (hr : scratch r = true) :
    Keeps f (moveD f a (.Fregidx r)) := by
  unfold moveD
  exact thenKeeps _ _ (fun _ => writes hr _)

theorem minKeeps (a b) {r : BitVec 5} (hr : scratch r = true) :
    Keeps f (minD f a b (.Fregidx r)) := by
  unfold minD
  exact thenKeeps _ _ (fun _ => writes hr _)

theorem cmpKeeps (a b d eq) : Keeps f (compareD f a b d eq) := by
  unfold compareD
  exact thenKeeps _ _ (fun _ => thenKeeps _ _ (fun _ => unchanged _))

theorem binaryKeeps (a b rm) {r : BitVec 5} (hr : scratch r = true) (op) :
    Keeps f (binary f a b rm (.Fregidx r) op) := by
  unfold binary
  apply thenKeeps
  intro mode
  split
  · exact thenKeeps _ _ (fun _ => writes hr _)
  · exact unchanged _

theorem convertKeeps (op a rm) {r : BitVec 5} (hr : scratch r = true) :
    Keeps f (convertWith op f a rm (.Fregidx r)) := by
  unfold convertWith
  apply thenKeeps
  intro x
  apply thenKeeps
  intro mode
  split
  · exact thenKeeps _ _ (fun _ => writes hr _)
  · exact unchanged _

theorem intKeeps (m : SailM ExecutionResult) : Keeps f (do pure (← m, f)) :=
  thenKeeps _ _ (fun _ => unchanged _)

end Libp2p.PeerScore.RISCV64
