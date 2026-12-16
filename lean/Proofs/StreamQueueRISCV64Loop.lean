import Proofs.StreamQueueRISCV64Copy
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open MsPut.RISCV64 (writeByte)

theorem emitEq (p : Mapping) (a : Address) (xs : List Byte) (eq : t.mem = u.mem) :
    (emit (writeByte p) a t xs).mem = (emit (writeByte p) a u xs).mem := by
  induction xs generalizing t u a with
  | nil => exact eq
  | cons x xs ih =>
    rw [emit,emit]
    exact ih _ (MsPut.RISCV64.byte_congr eq)

theorem plusSucc (a : Word) (n : Nat) : a + word (n+1) = a+1+word n := by
  unfold word
  rw [Nat.add_comm,BitVec.ofNat_add,BitVec.add_assoc]
  rfl


theorem copyAll (e : Boundary c p s) (xs : List Byte) (a d : Word) (fit : xs.length < 2^64)
    (ht : Held c p s t (nextIndex xs.length) a d (word xs.length))
    (src : ∀ i < xs.length, Bytes c.src c.q.count (a+word i))
    (bytes : ∀ i (hi : i < xs.length), (p.view s).byteAt (a+word i) = xs[i])
    (dest : ∀ i < xs.length, c.payload (d+word i)) :
    ∃ u, Segment c.base c.caller t (copyTrace (copyStep c) a d xs.length) u ∧
      Held c p s u 35 (a+word xs.length) (d+word xs.length) 0 ∧
      u.mem = (emit (writeByte p) d t xs).mem := by
  induction xs generalizing t a d with
  | nil =>
    simp only [List.length_nil,copyTrace,emit,word,BitVec.add_zero] at ht ⊢
    exact ⟨t,.done _,ht,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at ht fit src dest ⊢
    rw [nextIndex,if_neg (by omega)] at ht
    obtain ⟨u,path,hu,mem⟩ := copyOne (x:=x) e ht
      (by simpa [word] using dest 0 (by omega)) fit
      (by simpa [word] using src 0 (by omega)) (by simpa [word] using bytes 0 (by simp))
    obtain ⟨z,steps,hz,final⟩ := ih (a+1) (d+1) (by omega) hu
      (fun i hi => by rw [←plusSucc]; exact src (i+1) (by omega))
      (fun i hi => by rw [←plusSucc]; exact bytes (i+1) (by simpa using hi))
      (fun i hi => by rw [←plusSucc]; exact dest (i+1) (by omega))
    rw [copyTrace,plusSucc,plusSucc,emit]
    exact ⟨z,path.append steps,hz,final.trans (emitEq _ _ _ mem)⟩

end Libp2p.StreamQueue.RISCV64
