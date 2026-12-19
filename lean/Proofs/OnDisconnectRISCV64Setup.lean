import Proofs.OnDisconnectRISCV64Search
import Proofs.OnDisconnectRISCV64Other
import Proofs.OnDisconnectRISCV64Close
import Proofs.OnDisconnectRISCV64Restore
import Requirements.OnDisconnectRISCV64Execution
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


structure Saved (c : Call) (m : Arm64.Memory) : Prop where
  reason : m.read64 (c.frame+40) = 7#64
  peer : m.read64 (c.frame+64) = index c.a.q
  primary : m.read64 (c.frame+72) = word (first c.a.q)

theorem Saved.keep (h : Saved c m)
    (preserve : ∀ j : Nat, c.localWord (c.frame+word j) → j+8 ≤ 96 →
      n.read64 (c.frame+word j) = m.read64 (c.frame+word j)) : Saved c n :=
  ⟨(preserve 40 ⟨40,by decide,by decide,by decide,rfl⟩ (by decide)).trans h.reason,
    (preserve 64 ⟨64,by decide,by decide,by decide,rfl⟩ (by decide)).trans h.peer,
    (preserve 72 ⟨72,by decide,by decide,by decide,rfl⟩ (by decide)).trans h.primary⟩

theorem Saved.put (e : Boundary c p s) (h : Saved c m) (j : Nat) (w : j = 48 ∨ j = 80) (v : Word) :
    Saved c (m.write64 (c.frame+word j) v) := by
  rcases w with rfl|rfl
  · refine ⟨?_ ,?_,?_⟩
    · exact (savedWord e _ (c.frame+48) (c.frame+40) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨40,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans h.reason
    · exact (savedWord e _ (c.frame+48) (c.frame+64) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans h.peer
    · exact (savedWord e _ (c.frame+48) (c.frame+72) _ ⟨48,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans h.primary
  · refine ⟨?_ ,?_,?_⟩
    · exact (savedWord e _ (c.frame+80) (c.frame+40) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨40,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans h.reason
    · exact (savedWord e _ (c.frame+80) (c.frame+64) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans h.peer
    · exact (savedWord e _ (c.frame+80) (c.frame+72) _ ⟨80,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans h.primary

theorem protectData (e : Boundary c p s) (h : Untouched c.a m n) {a : Word} (w : c.a.readWord a) :
    n.read64 a = m.read64 a :=
  Unchanged.whole (fun x hx => h x (Args.readable e.geometry w hx))

theorem placeData (e : Boundary c p s) (m : Arm64.Memory) {a : Word} (w : c.localWord a) (v : Word) :
    Untouched c.a m (m.write64 a v) := by
  intro x hx
  exact Except.store _ _ _ _ (fun hy => e.stackApart x (e.slot _ w x hy) hx)

theorem offsetNZ {n : Nat} (h : n ≠ 0) (fit : n < 2^64) : word n ≠ 0#64 := by
  intro bad
  have eq := congrArg BitVec.toNat bad
  simp [word,Nat.mod_eq_of_lt fit] at eq
  contradiction

theorem setup (e : Boundary c p s) (found : lookup c.a.q ≠ 0) (h : At c p s t (c.base+40))
    (pr : t.regs.get? .x14 = some (word (lookup c.a.q)))
    (prev : Untouched c.a (view p s) (view p t)) :
    ∃ u, Segment c.base c.caller t (setupEvents c) u ∧ At c p s u (c.base+100) ∧
      Saved c (view p u) ∧ Untouched c.a (view p s) (view p u) := by
  obtain ⟨a,ra,ha,ma,a0,a4⟩ := getPeer e h pr
  have ua : Untouched c.a (view p s) (view p a) := by rw [ma]; exact prev
  have data := initialData e
  obtain ⟨b,rb,hb,mb,b4⟩ := getPrimary e found ha a0 a4
    ((protectData e ua (.primary found)).trans (data.primary found))
    ((protectData e ua .table).trans data.table)
  have ub : Untouched c.a (view p s) (view p b) := by rw [mb]; exact ua
  have position : word c.a.q.primary * (1680#64) + word c.a.q.connections = word (first c.a.q) := by
    rw [BitVec.add_comm,first,word,BitVec.ofNat_add,BitVec.ofNat_mul]
  rw [position] at b4
  obtain ⟨d,rd,hd,md,d5⟩ := savePrimary e hb b4 ((protectData e ub .handle).trans data.handle)
  obtain ⟨u,ru,hu,mu⟩ := setKey e hd d5
  refine ⟨u,((ra.append rb).append rd).append ru,hu,?_,?_⟩
  · rw [mu,md]
    exact ⟨savedHere _ _ _,(savedWord e _ (c.frame+40) (c.frame+64) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨64,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans (savedHere _ _ _),
      (savedWord e _ (c.frame+40) (c.frame+72) _ ⟨40,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans ((savedWord e _ (c.frame+64) (c.frame+72) _ ⟨64,by decide,by decide,by decide,rfl⟩ ⟨72,by decide,by decide,by decide,rfl⟩ (by simp [BitVec.add_assoc])).trans (savedHere _ _ _))⟩
  · rw [mu,md]
    exact ((ub.trans (placeData e _ (⟨72,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+72)) _)).trans
      (placeData e _ (⟨64,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+64)) _)).trans (placeData e _ (⟨40,by decide,by decide,by decide,rfl⟩ : c.localWord (c.frame+40)) _)


end Libp2p.OnDisconnect.RISCV64
