import Proofs.MplexEmitName
import Proofs.MplexEmitDigits
import Proofs.MplexEmitRISCV64Wire
import Proofs.MplexEmitRISCV64Branch
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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


open SeenFind (AtByte)
open MsPut.RISCV64 (writeByte)
open IdxFind.RISCV64 (reg28 put28 reg29 put29 reg30 put30 reg31 put31)
variable {m n : Machine} {rs : List Record} {z : Spot}



theorem sendName (e : Boundary c p s) (g : Cursor)
    (fit : (g.pos c.q).toNat+48 ≤ span c.q)
    (st : Frame c p s t) (so : Delta p c.actionMem.Contains m t)
    (names : ∀ i < (digits c.q.id 20).length,
      (p.view m).byteAt (c.frame+112+word i) = (digits c.q.id 20)[i]!)
    (here : atName c g (openHeader c.q) 122 (c.frame+112+word (name c.q).length-1) (c.buffers.pos c.q g+Header.size c.q (openHeader c.q)) (name c.q).length t) :
    ∃ u, Segment c.base c.caller t (nameTrace (block c.base c.state c.frame c.request c.actions c.receipt c.q g) (c.frame) (c.buffers.pos c.q g) c.q) u ∧
      u.mem = (putBytes p t (c.buffers.pos c.q g+Header.size c.q (openHeader c.q)) (name c.q)).mem ∧ Frame c p s u ∧ Delta p c.actionMem.Contains m u ∧
      atName c g (openHeader c.q) 128 (c.frame+112+word (name c.q).length-1-word (name c.q).length) (c.buffers.pos c.q g+Header.size c.q (openHeader c.q)+word (name c.q).length) 0 u := by
  obtain ⟨pos,bound⟩ := nameRange c.q
  have size := openSize c.q
  have exactLen : (word (name c.q).length).toNat = (name c.q).length := by
    rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hx : ∀ j < (name c.q).length, c.localMem.Contains (c.frame+112+word (name c.q).length-1-word j) := by
    intro j hj
    obtain ⟨i,hi,eq,_⟩ := nameIndex c.q (c.frame+112) hj
    rw [eq]
    simp only [name,List.length_reverse] at bound
    apply Eq.mpr (congrArg c.localMem.Contains (show _ = address c.frame (112+ i) by simp [Call.buffers,Addresses.pos,address,word,BitVec.ofNat_add,BitVec.add_assoc]))
    exact region_contains_offset _ e.frameValid _ (by change _ < 224; omega)
  have hd : ∀ j < (name c.q).length, c.actionMem.Contains (c.buffers.pos c.q g+Header.size c.q (openHeader c.q)+word j) := by
    intro j hj
    apply Eq.mpr (congrArg c.actionMem.Contains (show _ = address c.actions ((g.pos c.q).toNat+(Header.size c.q (openHeader c.q)).toNat+j) by simp [Call.buffers,Addresses.pos,address,word,BitVec.ofNat_add,BitVec.add_assoc]))
    exact region_contains_offset _ e.actionValid _ (by change _ < span c.q; omega)
  apply copyName e g (openHeader c.q) _ _ (name c.q) bound st so (by rw [if_neg (by omega)]; exact here) rfl hx hd
  intro j hj
  obtain ⟨i,hi,eq,val⟩ := nameIndex c.q (c.frame+112) hj
  rw [outByte e so (hx j hj),eq,val]
  exact names i hi

end Libp2p.MplexEmit.RISCV64
