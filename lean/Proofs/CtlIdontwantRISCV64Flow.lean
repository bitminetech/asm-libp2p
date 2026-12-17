import Proofs.MsPutRISCV64Store
import Models.CtlIdontwantRISCV64Trace
import Proofs.CtlIdontwantRISCV64Parse
import Proofs.CtlIdontwantRISCV64Laws
noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 put28 put29)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open SeenFind (AtByte subrange)

def Pending (c : Call) (p : Mapping) (s t m : Machine) (i : Fin 120) (cur x len : Word) :=
  Live c p s t i ∧ t.mem = m.mem ∧ t.regs.get? .x10 = some (source c.q c.request) ∧
  t.regs.get? .x11 = some c.actions ∧ t.regs.get? .x12 = some c.ring ∧
  t.regs.get? .x13 = some cur ∧ t.regs.get? .x14 = some x ∧ t.regs.get? .x15 = some len

def Notice (c : Call) (p : Mapping) (s t m : Machine) (o : Response) :=
  Pending c p s t m 85 o.next o.value o.length ∧ t.regs.get? .x29 = some o.key

def Waiting (c : Call) (p : Mapping) (s t m : Machine) (i : Fin 120) (cur : Word) :=
  Live c p s t i ∧ t.mem = m.mem ∧ t.regs.get? .x10 = some (source c.q c.request) ∧
  t.regs.get? .x11 = some c.actions ∧ t.regs.get? .x12 = some c.ring ∧ t.regs.get? .x13 = some cur

def Copying (c : Call) (p : Mapping) (s t m : Machine) (i : Fin 120) (cur x len dst : Word) :=
  Pending c p s t m i cur x len ∧ t.regs.get? .x28 = some dst

def Header (c : Call) (p : Mapping) (s t m : Machine) (o : Response) (head : Word) :=
  Copying c p s t m 101 o.next o.value o.length (entry c.ring head) ∧
  t.regs.get? .x16 = some (bump c.q head)

def Review (c : Call) (p : Mapping) (s t m : Machine) :=
  Live c p s t 7 ∧ t.mem = m.mem ∧ t.regs.get? .x10 = some c.request ∧
  t.regs.get? .x11 = some c.actions ∧ t.regs.get? .x12 = some c.ring

def ReviewAt (c : Call) (p : Mapping) (s t m : Machine) :=
  Live c p s t 9 ∧ t.mem = m.mem ∧ t.regs.get? .x10 = some c.request ∧
  t.regs.get? .x11 = some c.actions ∧ t.regs.get? .x12 = some c.ring

def ExitAt (c : Call) (p : Mapping) (s t m : Machine) :=
  Live c p s t 118 ∧ t.mem = m.mem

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
  put (patchByte (prepared b 108 m) (p.physical a) x) .PC (sequentialTarget b 108)

theorem byte_other (p : Mapping) (b : Word) (m : Machine) (a : Word) (x : Byte)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (advanceByte p b m a x).regs.get? reg = m.regs.get? reg := by
  rw [advanceByte,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem Live.storeByte (l : Live c p s t 108) (e : Boundary c p s) {a : Word} (ok : c.payload a)
    (x : Byte) (dst : t.regs.get? .x28 = some a) (src : t.regs.get? .x16 = some (x.setWidth 64)) :
    Edge c 108 t (advanceByte p c.base t a x) ∧ Live c p s (advanceByte p c.base t a x) 109 := by
  let m := prepared c.base 108 t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have grant := MsPut.RISCV64.byteStoreRAM x (e.writeByte _ prep a ok)
    (reg28 m a ((prepare_read (by decide)).trans dst)) (BitVec.add_zero a)
  have eff := execute_store_byte m _ (.Regidx 16) (.Regidx 28) (x.setWidth 64) 0
    (reg16 m _ ((prepare_read (by decide)).trans src)) (by simpa [BitVec.truncate_eq_setWidth] using grant)
  have target : (patchByte m (p.physical a) x).regs.get? .nextPC = some (sequentialTarget c.base 108) :=
    read_put _ _ _
  have own : c.owned a := .inr (e.byteSpan _ ok)
  have stable : Stable p s (patchByte m (p.physical a) x) :=
    ⟨prep.registers,prep.tags,prep.effects,prep.cycles,prep.choices,
      prep.ordinary.trans (RAMFrame.insert (e.ordinary _ own) _)⟩
  refine ⟨l.step e eff target,stable.put .PC _ rfl,?_,?_⟩
  · intro k hk
    have fit : image.length ≤ executableExtent := by decide +kernel
    change (p.view (patchByte t (p.physical a) x)).byteAt _ = _
    exact (view_patch_peer _ _ _ _ _ (e.apart _ own _ (.inl (region_contains_offset _ e.textValid k (Nat.lt_of_lt_of_le hk fit))))).trans (l.loaded k hk)
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ 108 109 rfl))


end Libp2p.CtlIdontwant.RISCV64
