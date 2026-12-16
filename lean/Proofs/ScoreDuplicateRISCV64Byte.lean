import Proofs.ScoreDeliveryRISCV64Scalar
import Proofs.MsPutRISCV64Store
import Proofs.ScoreDuplicateRISCV64Writes
noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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


open VarintLength.RISCV64 (patchByte)
open Sail.ConcurrencyInterfaceV1.PreSail

private theorem execute_store_byte (s after : Machine) (src dst : regidx) (word : BitVec 64)
    (offset : BitVec 12) (read : (rX_bits src).run s = .ok word s)
    (write : (vmem_write dst (sign_extend (m := 64) offset) 1 (word.truncate 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) after) :
    (execute_STORE offset src dst 1).run s = .ok (.Retire_Success ()) after := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      word.truncate 8 := by
    change (word.extractLsb' 0 8).setWidth 8 = word.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

theorem execute_srli8 (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (8 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 8 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (8 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (8 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl

theorem slotRegion (e : Boundary c p s) {a : Word} (h : c.slotByte a) : c.stateMem.Contains a := by
  have size := (slotFits e.valid h.1).2
  rcases h.2 with rfl|rfl
  · rw [slotLocation]
    exact region_contains_offset _ e.stateValid _ (by change _ < c.q.extent; omega)
  · rw [slotLocation]
    change c.stateMem.Contains (c.state + word _ + word 1)
    unfold word
    rw [address_offset]
    exact region_contains_offset _ e.stateValid _ (by change _ < c.q.extent; omega)

theorem countRegion (e : Boundary c p s) : c.writable (seenAddr c.state c.q+64) := by
  refine .inr ⟨c.q.seen+64,⟨?_,?_⟩,?_⟩
  · have := e.valid.seenAligned; omega
  · have := e.valid.seenExtent; omega
  · simp only [seenAddr,word,BitVec.ofNat_add,BitVec.add_assoc]; rfl

theorem Delta.byte {P : Address → Prop} (d : Delta p P s t) {a : Address} (h : P a) (v : BitVec 8) :
    Delta p P s (MsPut.RISCV64.writeByte p t a v) := by
  intro x hx
  simp only [MsPut.RISCV64.writeByte,patchByte,Std.ExtHashMap.getElem?_insert,beq_iff_eq,BitVec.toNat_inj,
    if_neg (Ne.symm (hx a h)),d _ hx]

def stored (c : Call) (p : Mapping) (i : Fin 58) (t : Machine) (a : Address) (v : BitVec 8) :=
  put (MsPut.RISCV64.writeByte p (prepared c.base i t) a v) .PC (sequentialTarget c.base i)

theorem byteWrite (e : Boundary c p s) {i j : Fin 58} (l : Live c p s t i) {a base : Address} (off : BitVec 12) (eq : base + sign_extend (m := 64) off = a)
    (ha : c.slotByte a) (ptr : t.regs.get? .x17 = some base) {v : Word}
    (src : regidx) (val : (rX_bits src).run (prepared c.base i t) = .ok v (prepared c.base i t))
    (shape : (siteAt i).scalar = .STORE (off,src,.Regidx 17,1))
    (seq : sequentialTarget 0 i = sitePC 0 j)
    (h : Delta p c.owned s t) :
    Edge c i t (stored c p i t a (v.truncate 8)) ∧
    Live c p s (stored c p i t a (v.truncate 8)) j := by
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ok : c.owned a := .inr (.inl (slotRegion e ha))
  have grant := MsPut.RISCV64.byteStoreRAM (v.truncate 8) (e.writeByte _ prep _ ha)
    (reg17 m _ ((prepare_read (by decide)).trans ptr)) eq
  have ex := execute_store_byte m _ src (.Regidx 17) v off val grant
  have st : Stable p s (patchByte m (p.physical a) (v.truncate 8)) :=
    ⟨prep.registers,prep.tags,prep.effects,prep.cycles,prep.choices,
      prep.ordinary.trans (RAMFrame.insert (e.ordinary _ ok) _),prep.control⟩
  have next : (patchByte m (p.physical a) (v.truncate 8)).regs.get? .nextPC = some (sequentialTarget c.base i) :=
    read_put _ _ _
  refine ⟨l.step e (by rw [shape];exact ex) next,st.put .PC _ rfl,
    keepImage e (h.byte ok (v.truncate 8)) (fun _ x => x),
    (read_put _ _ _).trans (congrArg some (pc_next _ i j seq))⟩

theorem stored_other (c : Call) (p : Mapping) (i : Fin 58) (t : Machine) (a : Address) (v : BitVec 8)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (stored c p i t a v).regs.get? r = t.regs.get? r := by
  rw [stored,read_put_other _ _ _ _ pc]
  exact prepare_read next

end Libp2p.ScoreDuplicate.RISCV64
