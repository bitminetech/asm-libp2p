import Proofs.MsPutRISCV64Store
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MsTakeRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MsTake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 56}


open VarintLength.RISCV64 (patchByte view_patch_peer)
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


def advanceByte (p : Mapping) (b : Word) (m : Machine) (a : Word) (x : Byte) :=
  put (patchByte (prepared b 13 m) (p.physical a) x) .PC (sequentialTarget b 13)

theorem byte_other (p : Mapping) (b : Word) (m : Machine) (a : Word) (x : Byte)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (advanceByte p b m a x).regs.get? reg = m.regs.get? reg := by
  rw [advanceByte,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem Live.storeByte (l : Live c p s t 13) (e : Boundary c p s) {a : Word} (ok : c.saved a)
    (x : Byte) (dst : t.regs.get? .x30 = some a) (src : t.regs.get? .x28 = some (x.setWidth 64)) :
    Edge c 13 t (advanceByte p c.base t a x) ∧ Live c p s (advanceByte p c.base t a x) 14 := by
  let m := prepared c.base 13 t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have grant := MsPut.RISCV64.byteStoreRAM x (e.writeByte a ok _ prep)
    (reg30 m a ((prepare_read (by decide)).trans dst)) (BitVec.add_zero a)
  have eff := execute_store_byte m _ (.Regidx 28) (.Regidx 30) (x.setWidth 64) 0
    (reg28 m _ ((prepare_read (by decide)).trans src)) (by simpa [BitVec.truncate_eq_setWidth] using grant)
  have target : (patchByte m (p.physical a) x).regs.get? .nextPC = some (sequentialTarget c.base 13) :=
    read_put _ _ _
  have own : c.owned a := .inl (savedPart e ok)
  have stable : Stable p s (patchByte m (p.physical a) x) :=
    ⟨prep.registers,prep.tags,prep.effects,prep.cycles,prep.choices,
      prep.ordinary.trans (RAMFrame.insert (e.ordinary _ own) _)⟩
  refine ⟨l.step e eff target,stable.put .PC _ rfl,?_,?_⟩
  · intro k hk
    have fit : image.length ≤ executableExtent := by decide +kernel
    change (p.view (patchByte t (p.physical a) x)).byteAt _ = _
    exact (view_patch_peer _ _ _ _ _ (e.apart _ own _ (.inl (region_contains_offset _ e.textValid k (Nat.lt_of_lt_of_le hk fit))))).trans (l.loaded k hk)
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ 13 14 rfl))

theorem Live.loadByte {i j : Fin 56} (l : Live c p s t i) (e : Boundary c p s)
    {a ptr : Word} {x : Byte} (imm : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (imm,.Regidx 28,.Regidx 28,true,1))
    (ok : c.readable a 1) (effective : ptr + sign_extend (m := 64) imm = a)
    (known : t.regs.get? .x28 = some ptr) (value : (p.view t).byteAt a = x)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := advanceRegister c.base i t .x28 (x.setWidth 64)
    Edge c i t n ∧ Live c p s n j := by
  apply l.writeReg e _ _ rfl (by decide) seq
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,trans⟩ := e.dataProfile _ prep
  have mapped := byte_vmem_from_RAM status mode ms mprv user trans (e.read m prep a 1 ok).ordinary
  have access := IdLess.RISCV64.vmem_read_address (reg28 m _ ((prepare_read (by decide)).trans known))
    effective (e.readUnmasked _ prep a 1 ok) mapped
  rw [shape,← value]
  exact IdLess.RISCV64.execute_load_byte m imm (.Regidx 28) (.Regidx 28) _ _ (put28 m _) access

end Libp2p.MsTake.RISCV64
