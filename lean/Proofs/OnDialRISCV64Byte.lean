import Proofs.MsPutRISCV64Store
import Proofs.IdLessRISCV64Support
import Proofs.OnDialRISCV64Fields
noncomputable section
namespace Libp2p.OnDial.RISCV64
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


theorem byteRead (e : Boundary c p s) (l : Live c p s t 51) {i : Nat} (hi : i < c.q.idLen)
    (ptr : t.regs.get? .x7 = some (c.request+word i))
    (h : Delta p c.rest (spills c p s) t) :
    let n := advanceRegister c.base 51 t .x6 ((c.q.expected i).setWidth 64)
    Recorded c (event c.base 51 (some (c.request+word i+64,1))) t n ∧ Live c p s n 52 := by
  let m := prepared c.base 51 t
  have ready : Stable p s m := l.stable.put .nextPC _ rfl
  obtain ⟨st, mode, atStatus, mp, user, trans⟩ := e.dataProfile m ready
  have mapped := byte_vmem_from_RAM st mode atStatus mp user trans (e.idRead i hi m ready).ordinary
  have src := reg7 m _ ((prepare_read (by decide)).trans ptr)
  have access := IdLess.RISCV64.vmem_read_address src (show c.request+word i+64#64 = _ from rfl)
    (e.idUnmasked i hi m ready) mapped
  change (vmem_read (.Regidx 7) 64 1 (.Load .Data) false false false).run m =
    .ok (.Ok ((p.view t).byteAt (c.request+word i+64))) m at access
  have atID : c.requestMem.Contains (c.request+word i+64) := by
    have lim := e.valid.bounded
    rw [show c.request+word i+64 = c.request+word (i+64) by
      simp only [word,BitVec.ofNat_add,BitVec.add_assoc];rfl]
    exact region_contains_offset _ e.requestValid _ (show i+64 < 128 by omega)
  have id := (ownedChange e h).outside e (fun _ z => z) (.inr (.inl atID))
  rw [id,e.expected i hi] at access
  have ex := IdLess.RISCV64.execute_load_byte m 64 (.Regidx 7) (.Regidx 6) _ _ (put6 m _) access
  obtain ⟨edge,live⟩ := l.writeReg (j := 52) e .x6 ((c.q.expected i).setWidth 64) rfl (by decide) rfl ex
  refine ⟨edge.recorded ?_,live⟩
  change event c.base 51 ((t.regs.get? .x7).map (fun x => (x + 64#64,1))) = _
  rw [ptr];rfl

def stored (c : Call) (p : Mapping) (t : Machine) (a : Address) (v : BitVec 8) :=
  put (writeByte p (prepared c.base 53 t) a v) .PC (sequentialTarget c.base 53)

theorem idRest (e : Boundary c p s) (nz : offset c.q ≠ 0) (i : Nat) (hi : i < c.q.idLen) :
    c.rest (c.row+word i+80) :=
  .inr (.inl (fieldState e nz (idTail c i (Nat.lt_of_lt_of_le hi e.valid.bounded))))

theorem byteWrite (e : Boundary c p s) (l : Live c p s t 53) {i : Nat} (hi : i < c.q.idLen)
    (nz : offset c.q ≠ 0)
    (ptr : t.regs.get? .x7 = some (c.row+word i)) {v : BitVec 8} (val : t.regs.get? .x6 = some (v.setWidth 64))
    (h : Delta p c.rest (spills c p s) t) :
    Recorded c (event c.base 53 (some (c.row+word i+80,1))) t (stored c p t (c.row+word i+80) v) ∧
    Live c p s (stored c p t (c.row+word i+80) v) 54 := by
  let m := prepared c.base 53 t
  let a := c.row+word i+80
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ha := idRest e nz i hi
  have ok := restOwned e _ ha
  have grant := MsPut.RISCV64.byteStoreRAM ((v.setWidth 64).truncate 8) (e.idWrite i hi nz _ prep)
    (reg7 m _ ((prepare_read (by decide)).trans ptr)) (show c.row+word i+80#64 = a from rfl)
  have ex := execute_store_byte m _ (.Regidx 6) (.Regidx 7) (v.setWidth 64) 80
    (reg6 m _ ((prepare_read (by decide)).trans val)) grant
  have low : (v.setWidth 64).truncate 8 = v := by simp
  rw [low] at ex
  have st : Stable p s (patchByte m (p.physical a) v) :=
    ⟨prep.registers,prep.tags,prep.effects,prep.cycles,prep.choices,
      prep.ordinary.trans (RAMFrame.insert (e.ordinary _ ok) _)⟩
  have next : (patchByte m (p.physical a) v).regs.get? .nextPC = some (sequentialTarget c.base 53) :=
    read_put _ _ _
  have change : Delta p c.rest (spills c p s) (stored c p t a v) := (h.byte ha v).same rfl
  refine ⟨Edge.recorded (l.step e ex next) ?_,st.put .PC _ rfl,
    keepImage e (ownedChange e change) (fun _ z => z),
    (read_put _ _ _).trans (congrArg some (pc_next _ 53 54 rfl))⟩
  change event c.base 53 ((t.regs.get? .x7).map (fun x => (x + 80#64,1))) = _
  rw [ptr];rfl

theorem afterStore (c : Call) (p : Mapping) (t : Machine) (a : Address) (v : BitVec 8) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (stored c p t a v).regs.get? r = t.regs.get? r := by
  rw [stored,read_put_other _ _ _ _ pc]
  exact prepare_read next


end Libp2p.OnDial.RISCV64
