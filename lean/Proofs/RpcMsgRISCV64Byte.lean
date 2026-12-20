import Proofs.MsPutRISCV64Store
import Proofs.IdLessRISCV64
import Proofs.RpcMsgRISCV64Scratch
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)

def protectedByte (c : Call) (x : Word) := covers c.frame 48 x ∨ covers (c.frame+624) 16 x

theorem Slots.byteAt (h : Slots c s m) (a : Word) (b : Byte)
    (away : ¬protectedByte c a) : Slots c s (m.write8 a b) := by
  apply h.retain
  intro j lo hi al
  apply Unchanged.whole
  intro x hx
  have ne : x ≠ a := by
    intro eq
    subst x
    apply away
    exact .inl (hx.slice (by omega))
  simp [Arm64.Memory.read8,Arm64.Memory.write8,ne]

open Sail.ConcurrencyInterfaceV1.PreSail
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


theorem Live.loadByte {i j : Fin 252} (l : Live c p s t i) (e : Boundary c p s)
    {a ptr : Word} {x : BitVec 8} (imm : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (imm,.Regidx 14,.Regidx 17,true,1))
    (ok : c.stackBytes a ∨ c.a.data a) (effective : ptr + sign_extend (m := 64) imm = a)
    (known : t.regs.get? .x14 = some ptr) (value : (p.view t).byteAt a = x)
    (seq : sequentialTarget 0 i = sitePC 0 j) :
    let n := advanceRegister c.base i t .x17 (x.setWidth 64)
    Edge c i t n ∧ Live c p s n j := by
  apply l.writeReg e _ _ rfl (by decide) seq
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨status,mode,ms,mprv,user,trans⟩ := e.dataProfile _ prep
  have mapped := byte_vmem_from_RAM status mode ms mprv user trans (e.byteRead m prep a ok).ordinary
  have access := IdLess.RISCV64.vmem_read_address (IdxFind.RISCV64.reg14 m _ ((prepare_read (by decide)).trans known))
    effective (e.byteUnmasked _ prep a ok) mapped
  rw [shape,← value]
  exact IdLess.RISCV64.execute_load_byte m imm (.Regidx 14) (.Regidx 17) _ _ (IdxFind.RISCV64.put17 m _) access



def advanceByte (p : Mapping) (b : Word) (i : Fin 252) (m : Machine) (a : Word) (x : Byte) :=
  put (patchByte (prepared b i m) (p.physical a) x) .PC (sequentialTarget b i)

theorem byte_other (p : Mapping) (b : Word) (i : Fin 252) (m : Machine) (a : Word) (x : Byte)
    (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (advanceByte p b i m a x).regs.get? reg = m.regs.get? reg := by
  rw [advanceByte,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem Live.storeByte {i j : Fin 252} (l : Live c p s t i) (e : Boundary c p s)
    {a : Word} (ok : c.owned a) (x : Byte) (dst : t.regs.get? .x15 = some a)
    (src : t.regs.get? .x17 = some (x.setWidth 64))
    (shape : (siteAt i).scalar = .STORE (0,.Regidx 17,.Regidx 15,1))
    (seq : sequentialTarget 0 i = sitePC 0 j) (frame : Same c p s t) :
    let u := advanceByte p c.base i t a x
    Edge c i t u ∧ Live c p s u j ∧ Same c p s u ∧ view p u = (view p t).write8 a x := by
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have grant := MsPut.RISCV64.byteStoreRAM x (e.writeByte _ prep a ok)
    (reg15 m a ((prepare_read (by decide)).trans dst)) (BitVec.add_zero a)
  have eff := execute_store_byte m _ (.Regidx 17) (.Regidx 15) (x.setWidth 64) 0
    (reg17 m _ ((prepare_read (by decide)).trans src)) (by simpa [BitVec.truncate_eq_setWidth] using grant)
  have target : (patchByte m (p.physical a) x).regs.get? .nextPC = some (sequentialTarget c.base i) :=
    read_put _ _ _
  have ordinary : p.ordinary (p.physical a) := by
    rw [e.flat]
    rcases ok with h|h
    · exact e.stack _ h
    · exact e.data _ (Args.writesData h)
  have stable : Stable p s (patchByte m (p.physical a) x) :=
    ⟨prep.registers,prep.tags,prep.effects,prep.cycles,prep.choices,
      prep.ordinary.trans (RAMFrame.insert ordinary _),prep.control⟩
  have kept : Same c p s (advanceByte p c.base i t a x) := by
    intro y mapped outside
    change (patchByte t (p.physical a) x).mem[y.toNat]? = _
    have ne : y ≠ a := fun h => outside (h.symm ▸ ok)
    simp [e.flat,patchByte,Std.ExtHashMap.getElem?_insert,BitVec.toNat_inj,ne,Ne.symm ne]
    exact frame y mapped outside
  refine ⟨l.step e ?_ target,⟨stable.put .PC _ rfl,Libp2p.RpcMsg.RISCV64.loaded e kept,
    (read_put _ _ _).trans (congrArg some (pc_next _ _ _ seq))⟩,kept,?_⟩
  · rw [shape]
    exact eff
  change view p (patchByte t (p.physical a) x) = _
  rw [e.flat,writeByte e]


end Libp2p.RpcMsg.RISCV64
