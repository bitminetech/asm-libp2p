import Proofs.VarintLengthX86_64Concurrency
import Proofs.QEvDropX86_64Prepare
import Proofs.CopyX86_64Equal

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open Copy.X86_64 (quiet)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

theorem slot_nat {base : Val} {s : Cpu} {records : Events} {accepted : Nat}
    (e : Entry base s records accepted) (i : Nat) (bounded : i ≤ 88) :
      (slot s i).toNat = s.regs.rsp.toNat - 80 + i := by
  have f : (frame s).toNat = s.regs.rsp.toNat - 80 :=
    BitVec.toNat_sub_of_le e.frameExtent.1
  rw [slot, BitVec.toNat_add, f, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have := e.frameExtent.2
  exact Nat.mod_eq_of_lt (by omega)

theorem slot_add (s : Cpu) (i j : Nat) :
    slot s i + BitVec.ofNat 64 j = slot s (i+j) := by
  rw [slot, slot, BitVec.ofNat_add, BitVec.add_assoc]

theorem slot_apart (s : Cpu) (i j : Nat) (iFit : i ≤ 80) (jFit : j ≤ 80)
    (gap : i+8 ≤ j ∨ j+8 ≤ i) :
    Disjoint (slot s i) 8 (slot s j) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have pair := ax.symm.trans ay
  rw [slot_add, slot_add, slot, slot] at pair
  have offsets := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s)).mp pair)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i+x < 2^64 by omega),
    Nat.mod_eq_of_lt (show j+y < 2^64 by omega)] at offsets
  omega

theorem prepared_agree {base : Val} {s : Cpu} {records : Events} {accepted : Nat} {p : Val} {n : Nat}
    (stack : Disjoint p n (frame s) 88) (count : Disjoint p n (countAddress s) 8) :
    Agree (preparedMemory base s records accepted) s.mem p n := by
  have apart (i : Nat) (bound : i+8 ≤ 88) : Disjoint p n (slot s i) 8 :=
    fun a x y => stack a x (slot_within s i 8 bound a y)
  unfold preparedMemory
  apply Agree.writeWord _ (apart 0 (by decide))
  apply Agree.writeWord _ (apart 48 (by decide))
  apply Agree.writeWord _ (apart 40 (by decide))
  apply Agree.writeWord _ (apart 32 (by decide))
  apply Agree.writeWord _ (apart 24 (by decide))
  apply Agree.writeWord _ (apart 16 (by decide))
  apply Agree.writeWord _ (apart 8 (by decide))
  exact (show Agree s.mem s.mem p n from fun _ _ => rfl).writeWord count

private theorem read_copy_words {base : Val} {s : Cpu} {records : Events} {accepted : Nat}
    (_e : Entry base s records accepted) :
    let m := preparedMemory base s records accepted
    let j := wordJob records accepted
    m.readSize .q (slot s 8) = j.mode ∧ m.readSize .q (slot s 16) = j.sourceExtent ∧
      m.readSize .q (slot s 24) = j.stateExtent ∧ m.readSize .q (slot s 32) = j.sourceOffset ∧
      m.readSize .q (slot s 40) = j.destinationOffset ∧ m.readSize .q (slot s 48) = j.count ∧
      m.readSize .q (slot s 0) = site base 24 := by
  dsimp only
  unfold preparedMemory
  repeat' apply And.intro
  all_goals
    repeat rw [readWord_disjoint _ _ _ _ (slot_apart s _ _ (by decide) (by decide) (by decide))]
    exact VarintLength.X86_64.read_write_word _ _ _

theorem read_job {base : Val} {s t : Cpu} {records : Events} {accepted : Nat}
    (e : Entry base s records accepted)
    (mem : t.mem = preparedMemory base s records accepted) (desc : t.regs.rdi = slot s 8) :
    Copy.X86_64.readJob t = wordJob records accepted := by
  obtain ⟨a,b,c,d,f,g,_⟩ := read_copy_words e
  simp only [Copy.X86_64.readJob, mem, desc]
  rw [show slot s 8 + (0 : Val) = slot s 8 by simp]
  change Copy.WordJob.mk _ ((preparedMemory base s records accepted).readSize .q (slot s 8 + BitVec.ofNat 64 8))
    ((preparedMemory base s records accepted).readSize .q (slot s 8 + BitVec.ofNat 64 16))
    ((preparedMemory base s records accepted).readSize .q (slot s 8 + BitVec.ofNat 64 24))
    ((preparedMemory base s records accepted).readSize .q (slot s 8 + BitVec.ofNat 64 32))
    ((preparedMemory base s records accepted).readSize .q (slot s 8 + BitVec.ofNat 64 40)) = _
  rw [slot_add, slot_add, slot_add, slot_add, slot_add]
  change Copy.WordJob.mk _ ((preparedMemory base s records accepted).readSize .q (slot s 16))
    ((preparedMemory base s records accepted).readSize .q (slot s 24))
    ((preparedMemory base s records accepted).readSize .q (slot s 32))
    ((preparedMemory base s records accepted).readSize .q (slot s 40))
    ((preparedMemory base s records accepted).readSize .q (slot s 48)) = _
  rw [a,b,c,d,f,g]

theorem return_word {base : Val} {s t : Cpu} {records : Events} {accepted : Nat}
    (e : Entry base s records accepted)
    (mem : t.mem = preparedMemory base s records accepted) (sp : t.regs.rsp = slot s 0) :
    Copy.X86_64.returnAddress t = site base 24 := by
  rw [Copy.X86_64.returnAddress, sp, mem]
  exact (read_copy_words e).2.2.2.2.2.2

theorem serialized {records : Events} {accepted : Nat} (valid : accepts records) :
    (wordJob records accepted).toJob = copyJob records accepted := by
  have bound := valid.1
  have total := count_conservation records accepted
  have fitsOrigin : partOffset + removed records accepted < 2^64 := by
    unfold partOffset capacity at *
    omega
  have fitsLength : byteCount (remaining records accepted) < 2^64 := by
    unfold capacity at bound
    omega
  unfold wordJob Copy.WordJob.toJob copyJob
  congr
  · exact Nat.mod_eq_of_lt fitsOrigin
  · exact Nat.mod_eq_of_lt fitsLength

theorem planned_range (s : Cpu) (records : Events) (accepted : Nat)
    (valid : accepts records) (separate : Val) :
    Copy.wordPlan (wordJob records accepted) separate (stateAddress s) =
      (0, some (partAddress s + BitVec.ofNat 64 (removed records accepted),
        partAddress s, BitVec.ofNat 64 (byteCount (remaining records accepted)))) := by
  rw [Copy.wordPlan_exact, serialized valid, resolve_copy records accepted _ _ valid]
  simp [partAddress, partOffset, BitVec.ofNat_add, BitVec.add_assoc]

end Libp2p.QEvDrop.X86_64
