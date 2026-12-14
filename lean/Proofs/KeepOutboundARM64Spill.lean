import Proofs.KeepOutboundARM64Array
import Proofs.KeepOutboundARM64Save

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)

attribute [local irreducible] spilled

theorem spilledNext (e : Entry c s) (n : Nat) :
    spilled s (n+1) = (spilled s n).write64 (c.stackAt n) (stackWord s n) := by
  rw [spilled_succ,spill,e.stack]
  rfl

theorem spillFrame (e : Entry c s) {n : Nat} (hn : n ≤ 12) :
    Frame c s (spilled s n) ∧ Contents c (spilled s n) c.input.peers := by
  induction n with
  | zero => rw [spilled_zero]; exact ⟨.initial e,e.list⟩
  | succ n ih =>
    obtain ⟨fr,ct⟩ := ih (by omega)
    rw [spilledNext e]
    exact ⟨fr.stackWrite e (by omega) _,ct.stackWrite e (by omega) _ rfl⟩

def Saved (c : Context) (s : State) (m : Memory) : Prop :=
  ∀ i < 12, m.read64 (c.stackAt i) = stackWord s i

theorem spillSaved (e : Entry c s) : Saved c s (spilled s 12) := by
  suffices allSlots : ∀ n ≤ 12, ∀ i < n, (spilled s n).read64 (c.stackAt i) = stackWord s i from
    allSlots 12 (by decide)
  intro n hn
  induction n with
  | zero => simp
  | succ n ih =>
    intro i hi
    rw [spilledNext e]
    by_cases h : i = n
    · subst i; exact read64_after_write64 _ _ _
    rw [read64_write64_disjoint _ _ _ _ (stackApart (by omega) (by omega) h)]
    exact ih (by omega) i (by omega)

theorem Saved.temp (h : Saved c s m) {k : Nat} (lo : 12 ≤ k) (hi : k < 14) (v : Address) :
    Saved c s (m.write64 (c.stackAt k) v) := by
  intro i h₁
  rw [read64_write64_disjoint _ _ _ _ (stackApart (by omega) hi (by omega))]
  exact h i h₁

theorem Saved.cell (h : Saved c s m) (e : Entry c s) {k : Nat}
    (hk : k < c.input.peers.length) (v : Peer) :
    Saved c s (m.write32 (c.cell k) v) := by
  intro i hi
  rw [← h i hi]
  apply Agree.read64
  intro a ha
  exact write32_outside _ _ _ _ (fun j eq =>
    (e.arrayApart _ (inArray e (listByte hk ⟨_,j.isLt,eq⟩))).1 (stackByte (by omega) ha))

theorem Frame.limit (h : Frame c s m) (e : Entry c s) {k : Nat} (hk : k < 3) :
    m.read64 (c.limits + BitVec.ofNat 64 (8*k)) =
    s.mem.read64 (c.limits + BitVec.ofNat 64 (8*k)) := by
  apply Agree.read64
  rintro a ⟨j,hj,rfl⟩
  have sep := e.limitsApart (c.limits + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 j) ⟨8*k+j,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  exact h.outside _ sep.1 (fun bad => sep.2 (inArray e bad))

end Libp2p.KeepOutbound.ARM64
