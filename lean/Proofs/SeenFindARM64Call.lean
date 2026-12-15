import Proofs.SeenFindARM64Setup

namespace Libp2p.SeenFind.ARM64
open Arm64
open VarintLength.ARM64 (ambient)
open IdxFind (Word Request)
open IdxFind.ARM64 (Contains)
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s : State} {q : Request}

@[local simp] theorem aux0 : (0 : Fin 14).val = 0 := rfl
@[local simp] theorem aux1 : (1 : Fin 14).val = 1 := rfl
@[local simp] theorem aux2 : (2 : Fin 14).val = 2 := rfl
@[local simp] theorem aux3 : (3 : Fin 14).val = 3 := rfl
@[local simp] theorem aux4 : (4 : Fin 14).val = 4 := rfl
@[local simp] theorem aux5 : (5 : Fin 14).val = 5 := rfl
@[local simp] theorem aux6 : (6 : Fin 14).val = 6 := rfl
@[local simp] theorem aux7 : (7 : Fin 14).val = 7 := rfl
@[local simp] theorem aux8 : (8 : Fin 14).val = 8 := rfl
@[local simp] theorem aux9 : (9 : Fin 14).val = 9 := rfl
@[local simp] theorem aux10 : (10 : Fin 14).val = 10 := rfl
@[local simp] theorem aux11 : (11 : Fin 14).val = 11 := rfl
@[local simp] theorem aux12 : (12 : Fin 14).val = 12 := rfl
@[local simp] theorem aux13 : (13 : Fin 14).val = 13 := rfl

structure Resume (b : Word) (s t : State) (q : Request) : Prop where
  run : IdxFind.ARM64.ObservedRun (b-144) (staged b s) (IdxFind.ARM64.events (b-144) s q) t
  pc : t.pc = b+16
  status : t.readReg64 .x0 = 0
  memory : t.mem = result s q
  stack : t.sp = frame s
  live : t.status = .Running
  other : ambient t = ambient (staged b s)
  preserved : ∀ r : BitVec 5, 16 ≤ r.toNat →
    t.readReg64 (.gpr r) = (staged b s).readReg64 (.gpr r)
  limit : (IdxFind.ARM64.events (b-144) s q).length ≤ (10*q.count+22)*q.entries.length + 20

theorem invoke (e : CallBoundary b s q) : ∃ t, Resume b s t q := by
  have cb := nested e
  obtain ⟨loc,pc,status,mem,_,trace⟩ := IdxFind.ARM64.call_execution cb
  have abi := IdxFind.ARM64.abi_roll (staged b s) (IdxFind.ARM64.callSites q)
  have run := loc.observed
  rw [trace] at run
  have sp := congrArg State.sp abi.1
  have live := congrArg State.status abi.1
  have limit : IdxFind.ARM64.TerminationClaim := IdxFind.ARM64.equal.termination
  obtain ⟨_,_,len,_⟩ := limit _ _ _ cb
  refine ⟨_,run,pc,status,mem,sp,live.trans e.running,abi.1,?_,len⟩
  intro r hr
  apply abi.2
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  intro bad
  rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> contradiction

theorem nonoverlap (m : Memory) (a v : Word) (i j : Nat)
    (lim : i ≤ 24) (cap : j ≤ 24) (away : i+8 ≤ j ∨ j+8 ≤ i) :
    (m.write64 (address a i) v).read64 (address a j) = m.read64 (address a j) := by
  have h : Stable (Contains (address a i) 8) m (m.write64 (address a i) v) :=
    (Stable.refl _ _).word (fun _ x => x)
  apply h.read64
  rintro k hk ⟨l,eq⟩
  have same : BitVec.ofNat 64 (j+k) = BitVec.ofNat 64 (i+l.val) := by
    apply (BitVec.add_right_inj a).mp
    simpa only [address,BitVec.ofNat_add,BitVec.add_assoc] using eq
  have vals := congrArg BitVec.toNat same
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at vals
  omega

theorem savedWords (s : State) :
    (spills s).read64 (frame s) = s.readReg64 .x29 ∧
    (spills s).read64 (frame s+8) = s.readReg64 .lr ∧
    (spills s).read64 (frame s+16) = s.readReg64 .x1 ∧
    (spills s).read64 (frame s+24) = s.readReg64 .x2 := by
  have stable (m : Memory) (v : Word) (i j : Nat) (hi : i ≤ 24) (hj : j ≤ 24)
      (apart : j+8 ≤ i) := nonoverlap m (frame s) v i j hi hj (Or.inr apart)
  have h8_0 := fun (m : Memory) (v : Word) => stable m v 8 0 (by decide) (by decide) (by decide)
  have h16_0 := fun (m : Memory) (v : Word) => stable m v 16 0 (by decide) (by decide) (by decide)
  have h16_8 := fun (m : Memory) (v : Word) => stable m v 16 8 (by decide) (by decide) (by decide)
  have h24_0 := fun (m : Memory) (v : Word) => stable m v 24 0 (by decide) (by decide) (by decide)
  have h24_8 := fun (m : Memory) (v : Word) => stable m v 24 8 (by decide) (by decide) (by decide)
  have h24_16 := fun (m : Memory) (v : Word) => stable m v 24 16 (by decide) (by decide) (by decide)
  simp [address] at h8_0 h16_0 h16_8 h24_0 h24_8 h24_16
  simp [spills,readWordWrite,h8_0,h16_0,h16_8,h24_0,h24_8,h24_16]

theorem kept (e : CallBoundary b s q) (a : Word) (inside : ∀ x, Contains a 8 x → Contains (frame s) 32 x) :
    (result s q).read64 a = (spills s).read64 a ∧ (expected s q).read64 a = (spills s).read64 a := by
  have away : ∀ i < 8, ¬Contains (s.readReg64 .x2) 8 (address a i) :=
    fun i hi => (e.privateStack _ (inside _ ⟨⟨i,hi⟩,rfl⟩)).2.2.2.2.1
  have h : Stable (Contains (s.readReg64 .x2) 8) (spills s) (result s q) :=
    (Stable.refl _ _).word (fun _ h => h)
  exact ⟨h.read64 away, (h.word (v := reference q) (fun _ h => h)).read64 away⟩

end Libp2p.SeenFind.ARM64
