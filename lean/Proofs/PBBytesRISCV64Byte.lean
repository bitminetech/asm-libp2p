import Proofs.PBBytesRISCV64Ready
noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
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

theorem byteRead (e : Boundary c p s) (l : Live c p s t 28) {a : Address} {x : Byte} (hi : ∃ i < c.q.count, a = address c.src i)
    (val : (p.view s).byteAt a = x)
    (ptr : t.regs.get? .x11 = some a)
    (h : Delta p c.owned s t) :
    let n := advanceRegister c.base 28 t .x16 (x.setWidth 64)
    Recorded c (event c.base 28 (some (a,1))) t n ∧ Live c p s n 29 := by
  let m := prepared c.base 28 t
  have ready : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨st, mode, atStatus, mp, user, trans⟩ := e.dataProfile m ready
  have mapped := byte_vmem_from_RAM st mode atStatus mp user trans
    (e.read m ready a 1 (.inr ⟨rfl,hi⟩)).ordinary
  have src := reg11 m _ ((prepare_read (by decide)).trans ptr)
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero a)
    (e.readUnmasked m ready a 1 (.inr ⟨rfl,hi⟩)) mapped
  change (vmem_read (.Regidx 11) 0 1 (.Load .Data) false false false).run m =
    .ok (.Ok ((p.view t).byteAt a)) m at access
  rw [Delta.outside e h (fun _ h => h) (.inr (.inr (.inl hi))),val] at access
  have ex := IdLess.RISCV64.execute_load_byte m 0 (.Regidx 11) (.Regidx 16) _ _ (put16 m _) access
  obtain ⟨edge,live⟩ := l.writeReg (j := 29) e .x16 (x.setWidth 64) rfl (by decide) rfl ex
  refine ⟨edge.recorded ?_,live⟩
  change event c.base 28 ((t.regs.get? .x11).map (fun x => (x + 0#64,1))) = _
  rw [ptr];simp

def stored (c : Call) (p : Mapping) (i : Fin 38) (t : Machine) (a : Address) (v : Byte) :=
  put (writeByte p (prepared c.base i t) a v) .PC (sequentialTarget c.base i)

theorem byteWrite (e : Boundary c p s) {i j : Fin 38} (l : Live c p s t i) {a : Address}
    (ha : c.payload a) (ptr : t.regs.get? .x14 = some a) {v : Word}
    (src : regidx) (val : (rX_bits src).run (prepared c.base i t) = .ok v (prepared c.base i t))
    (shape : (siteAt i).scalar = .STORE (0,src,.Regidx 14,1))
    (seq : sequentialTarget 0 i = sitePC 0 j)
    (h : Delta p c.owned s t) :
    Edge c i t (stored c p i t a (v.truncate 8)) ∧
    Live c p s (stored c p i t a (v.truncate 8)) j := by
  let m := prepared c.base i t
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ok : c.owned a := .inr ha
  have grant := MsPut.RISCV64.byteStoreRAM (v.truncate 8) (e.writeByte _ prep _ ha)
    (reg14 m _ ((prepare_read (by decide)).trans ptr)) (BitVec.add_zero a)
  have ex := execute_store_byte m _ src (.Regidx 14) v 0 val grant
  have st : Stable p s (patchByte m (p.physical a) (v.truncate 8)) :=
    ⟨prep.registers,prep.tags,prep.effects,prep.cycles,prep.choices,
      prep.ordinary.trans (RAMFrame.insert (e.ordinary _ ok) _)⟩
  have next : (patchByte m (p.physical a) (v.truncate 8)).regs.get? .nextPC = some (sequentialTarget c.base i) :=
    read_put _ _ _
  refine ⟨l.step e (by rw [shape];exact ex) next,st.put .PC _ rfl,
    keepImage e (h.byte ok (v.truncate 8)) (fun _ x => x),
    (read_put _ _ _).trans (congrArg some (pc_next _ i j seq))⟩

theorem stored_other (c : Call) (p : Mapping) (i : Fin 38) (t : Machine) (a : Address) (v : Byte)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (stored c p i t a v).regs.get? r = t.regs.get? r := by
  rw [stored,read_put_other _ _ _ _ pc]
  exact prepare_read next

end Libp2p.PBBytes.RISCV64
