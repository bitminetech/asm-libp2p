import Proofs.AppStreamARM64Call

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (read64_after_write64 write8_allPerm write8_perm)

set_option maxHeartbeats 400000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

theorem nestedAgree (base : Val) (s : State) (g : Geometry) {p : Val} {n : Nat}
    (stack : Disjoint p n (wholeFrame s) 48)
    (output : Disjoint p n (callOutput s) 8) :
    Agree (Stream.ARM64.finalMemory (invoke base s) g) (prefixMemory s) p n := by
  intro a inside
  have stackAway : ¬ Span (Stream.ARM64.frame (invoke base s)) 48 a := by
    rw [invokeFrame]
    exact stack a inside
  exact Stream.ARM64.final_outside (invoke base s) g a stackAway (output a inside)

theorem midAgree {base : Val} {s mid : State} {g : Geometry} (called : NestedResult base s g mid)
    {p : Val} {n : Nat} (privateAway : Disjoint p n (wholeFrame s) 96) :
    Agree mid.mem s.mem p n := by
  rw [called.memory]
  refine (nestedAgree base s g (fun a own lo => privateAway a own ?_)
    (fun a own out => privateAway a own (outputInFrame s out))).trans
    (prefixAgree s (appFrameApart privateAway))
  exact subspan (offset := 0) (size := 48) (by decide) (by simpa using lo)

theorem midCanRead {base : Val} {s mid : State} {g : Geometry} (called : NestedResult base s g mid)
    (p : Val) (n : Nat) (clean : s.mem.canRead p n = true) :
    mid.mem.canRead p n = true := by
  rw [called.memory]
  unfold Stream.ARM64.finalMemory
  apply write64_canRead
  apply Stream.ARM64.spent_canRead
  exact prefix_canRead s p n clean

theorem midPerm {base : Val} {s mid : State} {g : Geometry}
    (called : NestedResult base s g mid) (p : Val) :
    mid.mem.perm p = s.mem.perm p := by
  rw [called.memory, Stream.ARM64.final_perm]
  change (prefixMemory s).perm p = s.mem.perm p
  unfold prefixMemory
  have storePerm (m : Memory) (a v : Val) : (m.write64 a v).perm p = m.perm p := by
    simp only [Memory.write64, write8_perm]
  rw [storePerm, storePerm, storePerm, storePerm]

theorem midCanWrite {base : Val} {s mid : State} {g : Geometry} (called : NestedResult base s g mid)
    (p : Val) (n : Nat) : mid.mem.canWrite p n = s.mem.canWrite p n := by
  rw [called.memory]
  unfold Stream.ARM64.finalMemory
  have final (m : Memory) (a v : Val) :
      (m.write64 a v).canWrite p n = m.canWrite p n := by
    simp only [Memory.write64, Memory.canWrite, write8_allPerm]
  rw [final, Stream.ARM64.spent_canWrite]
  exact prefix_canWrite s p n

def savedWord (s : State) (i : Fin 4) : Val :=
  match i.val with
    | 0 => s.readReg64 .x29
    | 1 => s.readReg64 .lr
    | 2 => node s
    | _ => output s

def addr (s : State) (i : Fin 4) : Val :=
  match i.val with
  | 0 => frame s
  | 1 => frame s + 8
  | 2 => frame s + 16
  | _ => frame s + 24

theorem addr_add (s : State) (i : Fin 4) : addr s i = frame s + BitVec.ofNat 64 (8 * i.val) := by
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
  rcases cases with h | h | h | h
  · simp only [addr, h, Nat.mul_zero]
    exact (BitVec.add_zero _).symm
  all_goals simp only [addr, h] <;> rfl

theorem addrApart (s : State) (i j : Fin 4) (different : i ≠ j) :
    Disjoint (addr s i) 8 (addr s j) 8 := by
  have apart : (⟨i.val, by have := i.isLt; omega⟩ : Stream.ARM64.StackWord) ≠
      ⟨j.val, by have := j.isLt; omega⟩ :=
    fun eq => different (Fin.ext (congrArg (fun i : Stream.ARM64.StackWord => i.val) eq))
  rw [addr_add, addr_add]
  exact Stream.ARM64.slot_separate s ⟨i.val, by have := i.isLt; omega⟩
    ⟨j.val, by have := j.isLt; omega⟩ apart

theorem prefixWord (s : State) (i : Fin 4) :
    (prefixMemory s).read64 (addr s i) = savedWord s i := by
  have get0 : ∀ (m : Memory) (v : Val), (m.write64 (addr s i) v).read64 (addr s i) = v :=
    fun m v => read64_after_write64 m _ v
  have keep (m : Memory) (j : Fin 4) (ne : i ≠ j) (v : Val) :
      (m.write64 (addr s j) v).read64 (addr s i) = m.read64 (addr s i) :=
    (Agree.write64 (fun _ _ => rfl) (addrApart s i j ne)).read64
  have p0 : addr s 0 = frame s := rfl
  have p1 : addr s 1 = frame s + 8 := rfl
  have p2 : addr s 2 = frame s + 16 := rfl
  have p3 : addr s 3 = frame s + 24 := rfl
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by have := i.isLt; omega
    rcases h with h | h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))
  unfold prefixMemory
  rw [← p3, ← p2, ← p1, ← p0]
  rcases cases with rfl | rfl | rfl | rfl
  · rw [keep _ 3 (by decide), keep _ 2 (by decide), keep _ 1 (by decide), get0]
    rfl
  · rw [keep _ 3 (by decide), keep _ 2 (by decide), get0]
    rfl
  · rw [keep _ 3 (by decide), get0]
    rfl
  · rw [get0]
    rfl

theorem midWord {base : Val} {s mid : State} {g : Geometry} (called : NestedResult base s g mid)
    (i : Fin 4) : mid.mem.read64 (addr s i) = savedWord s i := by
  have upper : Disjoint (addr s i) 8 (wholeFrame s) 48 := by
    intro a hi lo
    obtain ⟨x, hx, eqx⟩ := hi
    obtain ⟨y, hy, eqy⟩ := lo
    have eq : 48#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 x = BitVec.ofNat 64 y := by
      apply (BitVec.add_right_inj (wholeFrame s)).mp
      rw [← BitVec.add_assoc, ← BitVec.add_assoc]
      exact (by simpa only [addr_add, frame_delta] using eqx.symm.trans eqy)
    have hn := congrArg BitVec.toNat eq
    have ii := i.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (48#64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (show 8 * i.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt (show y < 2^64 by omega)] at hn
    rw [Nat.mod_eq_of_lt (show 48 + 8 * i.val < 2^64 by omega),
      Nat.mod_eq_of_lt (show 48 + 8 * i.val + x < 2^64 by omega)] at hn
    omega
  have apart : Disjoint (addr s i) 8 (callOutput s) 8 := by
    rw [addr_add]
    exact Stream.ARM64.slot_separate s ⟨i.val, by have := i.isLt; omega⟩ 4
      (fun h => by have eq : i.val = 4 := congrArg (fun i : Stream.ARM64.StackWord => i.val) h; omega)
  rw [called.memory, (nestedAgree base s g upper apart).read64]
  exact prefixWord s i

end Libp2p.AppStream.ARM64
