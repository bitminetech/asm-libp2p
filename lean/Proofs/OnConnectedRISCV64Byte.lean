import Proofs.OnConnectedRISCV64Ready

noncomputable section
namespace Libp2p.OnConnected.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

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

theorem byteRead (e : Boundary c p s) (f : commit c.q) (l : Live c p s t 36) {i : Nat} (hi : i < 28)
    (ptr : t.regs.get? .x17 = some (address c.src i))
    (h : Delta p c.owned s t) :
    let n := advanceRegister c.base 36 t .x17 ((payload c.q i).setWidth 64)
    Recorded c (event c.base 36 (some (address c.src i,1))) t n ∧ Live c p s n 37 := by
  let a := address c.src i
  let m := prepared c.base 36 t
  have ready : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨st, mode, atStatus, mp, user, trans⟩ := e.dataProfile m ready
  have mapped := byte_vmem_from_RAM st mode atStatus mp user trans
    (e.read m ready a 1 (.inr ⟨rfl,f,i,hi,.inl rfl⟩)).ordinary
  have src := reg17 m _ ((prepare_read (by decide)).trans ptr)
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero a)
    (e.readUnmasked m ready a 1 (.inr ⟨rfl,f,i,hi,.inl rfl⟩)) mapped
  change (vmem_read (.Regidx 17) 0 1 (.Load .Data) false false false).run m =
    .ok (.Ok ((p.view t).byteAt (address c.src i))) m at access
  rw [tableRead e h i hi] at access
  have ex := IdLess.RISCV64.execute_load_byte m 0 (.Regidx 17) (.Regidx 17) _ _ (put17 m _) access
  obtain ⟨edge,live⟩ := l.writeReg (j := 37) e .x17 ((payload c.q i).setWidth 64) rfl (by decide) rfl ex
  refine ⟨edge.recorded ?_,live⟩
  change event c.base 36 ((t.regs.get? .x17).map (fun x => (x + 0#64,1))) = _
  rw [ptr];simp

def stored (c : Call) (p : Mapping) (t : Machine) (a : Address) (v : Byte) :=
  put (writeByte p (prepared c.base 38 t) a v) .PC (sequentialTarget c.base 38)

theorem byteWrite (e : Boundary c p s) (l : Live c p s t 38) {a : Address} (ha : commit c.q ∧ ∃ i < 28, a = address c.dst i)
    (ptr : t.regs.get? .x16 = some a) {v : Byte} (val : t.regs.get? .x17 = some (v.setWidth 64))
    (h : Delta p c.owned s t) :
    Recorded c (event c.base 38 (some (a,1))) t (stored c p t a v) ∧
    Live c p s (stored c p t a v) 39 := by
  let m := prepared c.base 38 t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ok : c.owned a := .inr ha
  have byte : VarintPut.RISCV64.OrdinaryByteWrite m a (p.physical a) := by
    obtain ⟨f,i,hi,eq⟩ := ha
    rw [eq]
    exact e.writeByte _ prep i hi f
  have grant := MsPut.RISCV64.byteStoreRAM ((v.setWidth 64).truncate 8) byte
    (reg16 m _ ((prepare_read (by decide)).trans ptr)) (BitVec.add_zero a)
  have ex := execute_store_byte m _ (.Regidx 17) (.Regidx 16) (v.setWidth 64) 0
    (reg17 m _ ((prepare_read (by decide)).trans val)) grant
  have low : (v.setWidth 64).truncate 8 = v := by simp
  rw [low] at ex
  have st : Stable p s (patchByte m (p.physical a) v) :=
    ⟨prep.registers,prep.tags,prep.effects,prep.cycles,prep.choices,
      prep.ordinary.trans (RAMFrame.insert (e.ordinary _ ok) _)⟩
  have next : (patchByte m (p.physical a) v).regs.get? .nextPC = some (sequentialTarget c.base 38) :=
    read_put _ _ _
  refine ⟨Edge.recorded (l.step e ex next) ?_,st.put .PC _ rfl,
    keepImage e (h.byte ok v) (fun _ x => x),
    (read_put _ _ _).trans (congrArg some (pc_next _ 38 39 rfl))⟩
  change event c.base 38 ((t.regs.get? .x16).map (fun x => (x + 0#64,1))) = _
  rw [ptr];simp

theorem afterStore (c : Call) (p : Mapping) (t : Machine) (a : Address) (v : Byte) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (stored c p t a v).regs.get? r = t.regs.get? r := by
  rw [stored,read_put_other _ _ _ _ pc]
  exact prepare_read next

end Libp2p.OnConnected.RISCV64
