import Proofs.PromiseKeepRISCV64Return

namespace Libp2p.PromiseKeep.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 9500000

def Unseen (p : Placement) (s m : Machine) (state query : Address) (idx : Nat) : Prop :=
  ∀ a n, (∀ j < n, (∃ d < 40, a + BitVec.ofNat 64 j = state + BitVec.ofNat 64 d) ∨
      Ahead query idx (a + BitVec.ofNat 64 j)) →
    mappedBytes (p.view m) a n = mappedBytes (p.view s) a n

theorem Unseen.advance {p : Placement} {s m : Machine} {state query : Address} {idx : Nat}
    (u : Unseen p s m state query idx) : Unseen p s m state query (idx+1) :=
  fun a n h => u a n (fun j hj => (h j hj).imp_right Ahead.weaken)

theorem Unseen.mark {p : Placement} {s m : Machine} {base state query stop row : Address}
    {q : Request} {idx : Nat} (u : Unseen p s m state query idx)
    (b : Boundary p s base state query stop q) (lt : idx < capacity) (atRow : row = record query idx) :
    Unseen p s (store p m row free) state query (idx+1) := by
  have inside : InTable query row := ⟨idx,lt,atRow⟩
  unfold store VarintLength.RISCV64.patchWord
  generalize e : List.range 8 = indices
  have valid : ∀ j ∈ indices, j < 8 := by rw [← e]; simp
  have prior := u.advance
  clear e u
  induction indices generalizing m with
  | nil => exact prior
  | cons j rest ih =>
    have hj := valid j (by simp)
    have owned : Owned q query (row + BitVec.ofNat 64 j) := room inside (by omega)
    have cont : p.physical (row + BitVec.ofNat 64 j) = p.physical row + BitVec.ofNat 64 j := by
      simpa using b.contiguous row inside 0 (by decide) (by decide) j hj
    apply ih (fun k hk => valid k (by simp [hk]))
    · intro a n h
      rw [VarintLength.RISCV64.mappedBytes_patch_peer]
      · exact prior a n h
      · intro i hi
        rw [← cont]
        rcases h i hi with ⟨d,small,eq⟩ | future
        · rw [eq]
          exact b.outputJobApart _ owned d small
        · have ownedA : Owned q query (a + BitVec.ofNat 64 i) := by
            obtain ⟨r,_,bound,d,hd,eq⟩ := future
            rw [eq]
            exact room ⟨r,bound,rfl⟩ hd
          exact fun eq => future.apart atRow hj (b.distinct _ _ ownedA owned eq)


structure Invariant (q : Request) (m t : Machine) (state row : Address) (n : Nat) : Prop where
  input : t.regs.get? .x10 = some state
  ptr : t.regs.get? .x11 = some row
  len : t.regs.get? .x12 = some (size q)
  count : t.regs.get? .x13 = some (BitVec.ofNat 64 n)
  sentinel : t.regs.get? .x14 = some free
  same : t.mem = m.mem

theorem view_eq {p : Placement} {t m : Machine} (same : t.mem = m.mem) : p.view t = p.view m := by
  simp only [Placement.view, same]

end Libp2p.PromiseKeep.RISCV64
