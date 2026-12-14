import Proofs.QEvDropX86_64Invoke
import Requirements.QEvDropX86_64Equal

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Copy.X86_64 (byteView)
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {base : Val} {s t u : Cpu} {records : Events} {accepted : Nat}

theorem countNat (e : Entry base s records accepted) :
    (countAddress s).toNat = (stateAddress s).toNat + 16 := by
  have extent := e.stateExtent
  unfold partOffset capacity at extent
  rw [countAddress, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (show (stateAddress s).toNat + 16 < 2^64 by omega)

theorem preparedByte {a : Val} (outside : ¬Span (frame s) 80 a) :
    (preparedMemory base s records accepted).read a =
      (s.mem.writeSize .q (countAddress s) (wordJob records accepted).count).read a := by
  have keep (i : Nat) (fit : i + 8 ≤ 80) (m : Mem) (v : Val) :
      (m.writeSize .q (slot s i) v).read a = m.read a :=
    VarintPut.X86_64.writeN_frame m _ _ v 8 (fun j hj hit => outside (subspan fit ⟨j,hj,hit⟩))
  unfold preparedMemory
  simp only [keep 0 (by decide), keep 8 (by decide), keep 16 (by decide), keep 24 (by decide),
    keep 32 (by decide), keep 40 (by decide), keep 48 (by decide)]

theorem countBytes (e : Entry base s records accepted) {address : Nat}
    (small : address < 2^64) (outside : ¬Span (frame s) 80 (BitVec.ofNat 64 address)) :
    byteView (preparedMemory base s records accepted) address =
      writeCount (byteView s.mem) (stateAddress s).toNat (byteCount (remaining records accepted)) address := by
  have count := countNat e
  have extent := e.stateExtent
  unfold partOffset capacity at extent
  have limit := (retained_wellFormed records accepted e.valid).1
  have fits : byteCount (remaining records accepted) < 2^64 := by unfold capacity at limit; omega
  unfold byteView writeCount
  rw [preparedByte outside]
  split <;> rename_i inside
  · let i := address - ((stateAddress s).toNat + 16)
    have hi : i < 8 := by unfold i; omega
    have point : BitVec.ofNat 64 address = countAddress s + BitVec.ofNat 64 i := by
      have eq : address = (countAddress s).toNat + i := by unfold i; omega
      exact (congrArg (BitVec.ofNat 64) eq).trans (by simp [BitVec.ofNat_add])
    rw [point, ← Copy.X86_64.readN_byte_lane _ _ hi (by decide)]
    let v := (wordJob records accepted).count
    have read : (s.mem.writeSize .q (countAddress s) v).readN (countAddress s) 8 = v :=
      VarintLength.X86_64.read_write_word _ _ _
    rw [read]
    apply UInt8.toNat.inj
    change ((BitVec.ofNat 64 (byteCount (remaining records accepted)) >>> (8*i)).setWidth 8).toNat = _
    simp [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt fits, i]
  · apply congrArg UInt8.ofBitVec
    apply VarintPut.X86_64.writeN_frame
    intro j hj eq
    change j < 8 at hj
    have nat := congrArg BitVec.toNat eq
    have smallj : j < 2^64 := by omega
    have fit : (stateAddress s).toNat + 16 + j < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt smallj, Nat.mod_eq_of_lt small,
      count, Nat.mod_eq_of_lt fit] at nat
    exact inside ⟨by omega, by omega⟩

theorem naturalSpan (e : Entry base s records accepted) {a : Nat}
    (h : Copy.Within (stateAddress s).toNat (partOffset + capacity) a) :
    Span (stateAddress s) (partOffset + capacity) (BitVec.ofNat 64 a) := by
  apply withinState
  have fit := e.stateExtent
  have small := Nat.lt_trans h.2 fit
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact h

def Snapshot (base : Val) (s t : Cpu) (records : Events) (accepted : Nat) : Prop :=
  Copy.X86_64.Shadow t.mem (Copy.runJob (byteView (preparedMemory base s records accepted))
    (copyJob records accepted) (slot s 56).toNat (stateAddress s).toNat).2

theorem copyResult (e : Entry base s records accepted) (shadow : Snapshot base s t records accepted)
    (status : t.regs.rax = 0) : referenceMatch s t records accepted := by
  refine ⟨status, ?_⟩
  intro a small outside
  have expected := congrArg (fun pair : Nat × Copy.Memory => pair.2 a)
    (copy_effect (byteView s.mem) records accepted (slot s 56).toNat (stateAddress s).toNat e.valid)
  unfold Copy.runJob at expected
  rw [resolve_copy _ _ _ _ e.valid] at expected
  rw [shadow a small, Copy.runJob, resolve_copy _ _ _ _ e.valid]
  dsimp only at expected ⊢
  rw [← expected]
  unfold Copy.reference
  split <;> rename_i inside
  · let x := (stateAddress s).toNat + (partOffset + removed records accepted) +
      (a - ((stateAddress s).toNat + partOffset))
    have valid := e.valid.1
    have sums := count_conservation records accepted
    have within : Copy.Within (stateAddress s).toNat (partOffset + capacity) x := by
      obtain ⟨lo, hi⟩ := inside
      dsimp [x]
      exact ⟨by omega, by omega⟩
    have apart : ¬Span (frame s) 80 (BitVec.ofNat 64 x) := by
      rintro ⟨j,hj,eq⟩
      exact e.stateFrame _ (naturalSpan e within) ⟨j,by omega,eq⟩
    exact countBytes e (Nat.lt_trans within.2 e.stateExtent) apart
  · exact countBytes e small outside

end Libp2p.QEvDrop.X86_64
