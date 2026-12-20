import Requirements.PeerScoreARM64Access
import Proofs.PeerScoreARM64Restore
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


theorem allCons {α : Type} {v : α → Prop} {xs : List α} {x : α} :
    AllIn v (x::xs) ↔ v x ∧ AllIn v xs := by simp [AllIn]

theorem allEmpty {α : Type} {v : α → Prop} : AllIn v [] := by simp [AllIn]

theorem allBoth {α : Type} {v : α → Prop} {xs ys : List α} :
    AllIn v (xs ++ ys) ↔ AllIn v xs ∧ AllIn v ys := by simp only [AllIn,List.forall_mem_append]

theorem allChoice {α : Type} {v : α → Prop} {xs ys : List α} {b : Prop} [Decidable b] :
    AllIn v (if b then xs else ys) ↔ if b then AllIn v xs else AllIn v ys := by split <;> rfl

theorem allMap {α β : Type} {v : β → Prop} {f : α → β} {xs : List α} :
    AllIn v (xs.map f) ↔ AllIn (fun x => v (f x)) xs := by simp [AllIn]

theorem stackRead (c : Call) (k : Nat) (hi : k < 160) (al : k % 8 = 0) :
    Readable c (c.frame+word k) 8 := .inl ⟨rfl,c.localAt k hi al⟩

theorem stackWrite (c : Call) (k : Nat) (hi : k < 160) (al : k % 8 = 0) :
    c.writable (c.frame+word k) := .inl (c.localAt k hi al)

theorem scanSafe (e : Boundary c s) (rows : List IpCount.Entry) (k : Nat)
    (len : k + rows.length = c.a.q.entries.length) :
    AllIn (Event.allowed c) ((IpCount.ARM64.referenceTrace c.count c.a.state c.a.q.address
      (c.a.peers+k*IpCount.stride) rows).map Event.ip) := by
  induction rows generalizing k with
  | nil =>
    simp [IpCount.ARM64.referenceTrace,IpCount.ARM64.scanEvent,allCons,allEmpty,Event.allowed]
  | cons row rest ih =>
    simp only [List.length_cons] at len
    have bound := (IpCount.record_bounds e.geometry.colocation (i:=k) (by omega)).2.2.1
    have rd (off n : Nat) (fit : off+n ≤ 120) :
        Readable c (c.a.state + word (c.a.peers+k*IpCount.stride) + word off) n :=
      .inr (.inl ⟨c.a.peers+k*IpCount.stride+off,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
    rw [IpCount.ARM64.referenceTrace,List.map_append,allBoth]
    constructor
    · rw [allMap,allMap]
      intro i _
      simp only [Event.allowed,IpCount.ARM64.scanEvent]
      repeat' split
      all_goals simp only [allCons,allEmpty,IpAllowed,and_true]
      · exact rd 4 4 (by decide)
      · exact rd 96 8 (by decide)
      · exact rd 104 8 (by decide)
      · exact rd 112 8 (by decide)
    · rw [show c.a.peers+k*IpCount.stride+IpCount.stride =
          c.a.peers+(k+1)*IpCount.stride by simp [Nat.add_mul,Nat.add_assoc]]
      exact ih _ (by omega)

theorem ipSafe (e : Boundary c s) : AllIn (Event.allowed c) (ipEvents c) := by
  have scan := scanSafe e c.a.q.entries 0 (Nat.zero_add _)
  simp only [Nat.zero_mul,Nat.add_zero] at scan
  simp only [ipEvents,IpCount.ARM64.publicObservations,IpCount.ARM64.setupObservations,
    IpCount.ARM64.returnObservations,List.map_append,List.map_cons,List.map_nil,
    allBoth,allCons,allEmpty,Event.allowed,IpAllowed,scan,and_true,true_and]
  refine ⟨⟨.inr (e.geometry.headerRead (k:=1328) (by decide)),.inr (e.geometry.headerRead (k:=1336) (by decide)),
    .inr (e.geometry.peerRead (k:=96) (by decide)),?_,?_⟩,c.localAt 104 (by decide) (by decide)⟩
  · rw [BitVec.add_assoc];exact .inr (e.geometry.peerRead (k:=104) (by decide))
  · rw [BitVec.add_assoc];exact .inr (e.geometry.peerRead (k:=112) (by decide))

end Libp2p.PeerScore.ARM64
