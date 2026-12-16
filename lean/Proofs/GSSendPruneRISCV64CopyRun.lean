import Proofs.GSSendPruneRISCV64Copy
noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open GSRpc (emit)
open MsPut.RISCV64 (writeByte)
theorem copyRun (e : Boundary c p s) (nz : place c.q ≠ 0)
    {a src : Word} {xs : List Byte} {m : Machine}
    (h : Copying c p s t src a (word xs.length) m)
    (lt : Delta p c.payload (allocated c p s) m) (limit : xs.length ≤ 256)
    (out : Offsets c.state c.q a xs.length)
    (readable : ∀ i (hi : i < xs.length), c.sourceByte (src+word i) ∧
      ∀ n, Delta p c.payload (allocated c p s) n → (p.view n).byteAt (src+word i) = xs[i]) :
    ∃ u, Segment c.base c.caller t (copies c src a xs.length) u ∧
      Queued c p s u (a+word xs.length) (emit (writeByte p) a m xs) := by
  induction xs generalizing t m src a with
  | nil =>
    obtain ⟨u,path,final⟩ := copyEnd e h
    refine ⟨u,path,?_⟩
    simpa [word,GSRpc.word,GSAlloc.word,emit] using final
  | cons x xs ih =>
    simp only [List.length_cons] at limit h out ⊢
    have one : word (xs.length+1) ≠ 0#64 := by
      intro eq
      have := congrArg BitVec.toNat eq
      simp [word,GSRpc.word,GSAlloc.word] at this
      omega
    have rd := readable 0 (by simp)
    have byte0 := rd.2 t (lt.same h.mem)
    have gr := rd.1
    simp [word,GSRpc.word,GSAlloc.word] at gr byte0
    obtain ⟨v,head,hv⟩ := copyStep e nz h one out.head gr byte0
    rw [show word (xs.length+1)-1 = word xs.length by
      simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_sub_cancel]] at hv
    have tail := ih hv (lt.byte out.head x) (by omega) out.rest
    obtain ⟨u,path,final⟩ := tail (by
      intro i hi
      have rdNext := readable (i+1) (by simp; omega)
      rw [List.getElem_cons_succ,show src+word (i+1) = src+1+word i by rw [Nat.add_comm]; simp [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]] at rdNext
      exact rdNext)
    refine ⟨u,head.append path,?_⟩
    rw [Nat.add_comm xs.length,show word (1 + xs.length) = 1 + word xs.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
    exact final

end Libp2p.GSSendPrune.RISCV64
