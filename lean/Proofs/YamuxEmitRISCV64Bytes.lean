import Proofs.ChunkTakeRISCV64Byte
import Proofs.GSRpcRISCV64Shifts
import Proofs.YamuxEmitRISCV64Words
import Proofs.YamuxEmitRISCV64Branch
noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 8500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte)
open IdxFind.RISCV64 (reg28 put28)
variable {m n : Machine} {rs : List Record} {z : Spot}

open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)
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


variable {i j k : Fin 337}

theorem loadHeaderByte (e : Boundary c p s) (l : Live c p s t i) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (imm,.Regidx 2,.Regidx 5,true,1))
    (seq : sequentialTarget 0 i = sitePC 0 j)
    (sp : t.regs.get? .x2 = some c.frame) {a : Word} (ha : c.localMem.Contains a)
    (ea : c.frame + sign_extend (m:=64) imm = a)
    {x : BitVec 8} (value : (p.view t).byteAt a = x) :
    let n := advanceRegister c.base i t .x5 (x.setWidth 64)
    Recorded c (event c.base i (some (a,1))) t n ∧ Live c p s n j := by
  let m := prepared c.base i t
  have ready : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨st,mode,atStatus,mp,user,trans⟩ := e.dataProfile m ready
  have hi : c.readable a 1 := .inr ⟨rfl,ha⟩
  have mapped := byte_vmem_from_RAM st mode atStatus mp user trans
    (e.read m ready a 1 hi).ordinary
  have src := read_x2 m _ ((prepare_read (by decide)).trans sp)
  have access := IdLess.RISCV64.vmem_read_address src ea (e.readUnmasked m ready a 1 hi) mapped
  change (vmem_read (.Regidx 2) (sign_extend (m:=64) imm) 1 (.Load .Data) false false false).run m =
    .ok (.Ok ((p.view t).byteAt a)) m at access
  rw [value] at access
  have ex := IdLess.RISCV64.execute_load_byte m imm (.Regidx 2) (.Regidx 5) _ _ (put5 m _) access
  obtain ⟨edge,live⟩ := l.writeReg (j := j) e .x5 (x.setWidth 64) rfl (by decide) seq (by rw [shape];exact ex)
  refine ⟨edge.recorded ?_,live⟩
  unfold observe
  rw [shape]
  change event c.base i ((t.regs.get? .x2).map (fun y => (y + sign_extend (m:=64) imm,1))) = _
  rw [sp]; simp only [Option.map_some,ea]

def storedByte (c : Call) (p : Mapping) (i : Fin 337) (t : Machine) (a : Word) (v : BitVec 8) :=
  put (MsPut.RISCV64.writeByte p (prepared c.base i t) a v) .PC (sequentialTarget c.base i)

theorem storeHeaderByte (e : Boundary c p s) (l : Live c p s t i) (imm : BitVec 12)
    (shape : (siteAt i).scalar = .STORE (imm,.Regidx 5,.Regidx 10,1))
    (seq : sequentialTarget 0 i = sitePC 0 j)
    {d a : Word} (ptr : t.regs.get? .x10 = some d) (ha : c.actionMem.Contains a)
    (ea : d + sign_extend (m:=64) imm = a) {x : BitVec 8}
    (v5 : t.regs.get? .x5 = some (x.setWidth 64)) :
    Recorded c (event c.base i (some (a,1))) t (storedByte c p i t a x) ∧
    Live c p s (storedByte c p i t a x) j := by
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ok : c.owned a := .inr (.inr (.inr (.inl ha)))
  have grant := MsPut.RISCV64.byteStoreRAM ((x.setWidth 64).truncate 8) (e.writeByte _ prep _ ha)
    (reg10 m _ ((prepare_read (by decide)).trans ptr)) ea
  have ex := execute_store_byte m _ (.Regidx 5) (.Regidx 10) (x.setWidth 64) imm
    (reg5 m _ ((prepare_read (by decide)).trans v5)) grant
  have cv : (x.setWidth 64).truncate 8 = x := by simp [BitVec.truncate]
  rw [cv] at ex
  have st : Stable p s (patchByte m (p.physical a) x) :=
    ⟨prep.registers,prep.tags,prep.effects,prep.cycles,prep.choices,
      prep.ordinary.trans (RAMFrame.insert (e.ordinary _ ok) _)⟩
  have next : (patchByte m (p.physical a) x).regs.get? .nextPC = some (sequentialTarget c.base i) :=
    read_put _ _ _
  have link : InstructionEdge c i t (storedByte c p i t a x) := l.step e (by rw [shape];exact ex) next
  refine ⟨link.recorded ?_,st.put .PC _ rfl,?_,
    (read_put _ _ _).trans (congrArg some (pc_next _ i j seq))⟩
  · unfold observe
    rw [shape]
    change event c.base i ((t.regs.get? .x10).map (fun y => (y + sign_extend (m:=64) imm,1))) = _
    rw [ptr]; simp only [Option.map_some,ea]
  · have z : Delta p c.actionMem.Contains t (storedByte c p i t a x) :=
      ChunkTake.RISCV64.Delta.byte (ChunkTake.RISCV64.Delta.refl p c.actionMem.Contains t) ha x
    intro k hk
    have len : image.length ≤ executableExtent := by decide +kernel
    exact (z.outside e (fun _ y => .inr (.inr (.inr (.inl y))))
      (.inl (region_contains_offset _ e.textValid k (Nat.lt_of_lt_of_le hk len)))).trans (l.loaded k hk)

theorem storedByte_other (c : Call) (p : Mapping) (i : Fin 337) (t : Machine) (a : Address) (v : BitVec 8)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (storedByte c p i t a v).regs.get? r = t.regs.get? r := by
  rw [storedByte,read_put_other _ _ _ _ pc]
  exact prepare_read next

end Libp2p.YamuxEmit.RISCV64
