import Requirements.PeerScoreX86_64Access
import Proofs.PeerScoreX86_64Restore
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

theorem allCons {α : Type} {v : α → Prop} {xs : List α} {x : α} :
    AllIn v (x::xs) ↔ v x ∧ AllIn v xs := by simp [AllIn]

theorem allEmpty {α : Type} {v : α → Prop} : AllIn v [] := by simp [AllIn]

theorem allBoth {α : Type} {v : α → Prop} {xs ys : List α} :
    AllIn v (xs ++ ys) ↔ AllIn v xs ∧ AllIn v ys := by simp only [AllIn,List.forall_mem_append]

theorem allChoice {α : Type} {v : α → Prop} {xs ys : List α} {b : Prop} [Decidable b] :
    AllIn v (if b then xs else ys) ↔ if b then AllIn v xs else AllIn v ys := by split <;> rfl

theorem allMap {α β : Type} {v : β → Prop} {f : α → β} {xs : List α} :
    AllIn v (xs.map f) ↔ AllIn (fun x => v (f x)) xs := by simp [AllIn]

theorem stackRead (c : Call) (k : Nat) (hi : k < 152) (al : k % 8 = 0) :
    Readable c (c.frame+word k) 8 := .inl ⟨rfl,.inl (c.localAt k hi al)⟩

theorem stackWrite (c : Call) (k : Nat) (hi : k < 152) (al : k % 8 = 0) :
    Writable c (c.frame+word k) 8 := ⟨rfl,.inl (.inl (c.localAt k hi al))⟩

theorem linkRead (c : Call) : Readable c (c.frame-8) 8 := .inl ⟨rfl,.inr (.inl rfl)⟩
theorem linkWrite (c : Call) : Writable c (c.frame-8) 8 := ⟨rfl,.inr rfl⟩

theorem scanSafe (e : Boundary rights c s) (rows : List IpCount.Entry) (k : Nat)
    (len : k + rows.length = c.a.q.entries.length) :
    AllIn (Event.allowed c) ((IpCount.X86_64.scanTrace c.count c.a.state c.a.q.address
      (c.a.peers+k*IpCount.stride) rows).map Event.ip) := by
  induction rows generalizing k with
  | nil =>
    simp [IpCount.X86_64.scanTrace,IpCount.X86_64.middleEvent,allCons,allEmpty,Allowed,Event.allowed]
  | cons row rest ih =>
    simp only [List.length_cons] at len
    have bound := (IpCount.record_bounds e.geometry.colocation (i:=k) (by omega)).2.2.1
    have rd (off n : Nat) (fit : off+n ≤ 120) :
        Readable c (c.a.state + word (c.a.peers+k*IpCount.stride) + word off) n :=
      .inr (.inl ⟨c.a.peers+k*IpCount.stride+off,by omega,by simp [word,BitVec.ofNat_add,BitVec.add_assoc]⟩)
    rw [IpCount.X86_64.scanTrace,List.map_append,allBoth]
    constructor
    · rw [allMap,allMap]
      intro i _
      by_cases a : i = 8
      · subst i;exact ⟨rd 4 4 (by decide),True.intro⟩
      by_cases b : i = 10
      · subst i;exact ⟨rd 96 8 (by decide),True.intro⟩
      by_cases d : i = 12
      · subst i;exact ⟨rd 104 8 (by decide),True.intro⟩
      by_cases f : i = 14
      · subst i;exact ⟨rd 112 8 (by decide),True.intro⟩
      simp [Event.allowed,Allowed,IpCount.X86_64.middleEvent,a,b,d,f]
    · rw [show c.a.peers+k*IpCount.stride+IpCount.stride =
          c.a.peers+(k+1)*IpCount.stride by simp [Nat.add_mul,Nat.add_assoc]]
      exact ih _ (by omega)

theorem ipSafe (e : Boundary rights c s) : AllIn (Event.allowed c) (ipEvents c) := by
  have scan := scanSafe e c.a.q.entries 0 (Nat.zero_add _)
  simp only [Nat.zero_mul,Nat.add_zero] at scan
  simp only [ipEvents,IpCount.X86_64.publicTrace,IpCount.X86_64.setupTrace,
    IpCount.X86_64.exitTrace,List.map_append,List.map_cons,List.map_nil,
    allBoth,allCons,allEmpty,Event.allowed,Allowed,scan,and_true,true_and]
  refine ⟨⟨.inr (e.geometry.headerRead (k:=1328) (by decide)),.inr (e.geometry.headerRead (k:=1336) (by decide)),
    .inr (e.geometry.peerRead (k:=96) (by decide)),?_,?_⟩,stackWrite c 40 (by decide) (by decide),linkRead c⟩
  · rw [BitVec.add_assoc];exact .inr (e.geometry.peerRead (k:=104) (by decide))
  · rw [BitVec.add_assoc];exact .inr (e.geometry.peerRead (k:=112) (by decide))

end Libp2p.PeerScore.X86_64
