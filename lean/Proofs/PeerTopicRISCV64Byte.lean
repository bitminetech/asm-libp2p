import Proofs.PeerTopicRISCV64Finish
import Proofs.MsPutRISCV64Store
noncomputable section
namespace Libp2p.PeerTopic.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 7500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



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


theorem loadName (e : Boundary c p s) (l : Live c p s t 27) (i : Nat) (hi : i < c.q.n)
    (ptr : t.regs.get? .x17 = some (c.topic+32+word i)) (same : SameOn p s t c.name) :
    let n := advanceRegister c.base 27 t .x17 ((c.q.payload i).setWidth 64)
    Edge c 27 t n ∧ Live c p s n 28 := by
  apply l.writeReg e .x17 _ rfl (by decide) rfl
  let a := c.topic+32+word i
  let m := prepared c.base 27 t
  have ready : Stable p s m := l.stable.put .nextPC _ rfl
  have loan : c.readable a 1 := .inr ⟨rfl,.inl ⟨i,hi,rfl⟩⟩
  obtain ⟨status,mode,ms,mp,user,tr⟩ := e.dataProfile m ready
  have mapped := byte_vmem_from_RAM status mode ms mp user tr (e.read m ready a 1 loan).ordinary
  have src := reg17 m _ ((prepare_read (by decide)).trans ptr)
  have access := IdLess.RISCV64.vmem_read_address src (BitVec.add_zero a)
    (e.readUnmasked m ready a 1 loan) mapped
  have inside : c.name.Contains a := by
    have hn := e.valid.name
    have eq : a = c.topic + word (32 + i) := by
      unfold a; rw [BitVec.add_assoc]
      exact congrArg (c.topic + ·) (BitVec.ofNat_add 32 i).symm
    rw [eq]
    exact region_contains_offset _ e.nameValid _ (show 32 + i < 456 by omega)
  have value : (p.view m).byteAt a = c.q.payload i := (same a inside).trans (e.payload i hi)
  rw [value] at access
  exact IdLess.RISCV64.execute_load_byte m 0 (.Regidx 17) (.Regidx 17) _ _ (put17 m _) access

def stored (p : Mapping) (b a : Address) (v : Byte) (t : Machine) :=
  put (patchByte (prepared b 29 t) (p.physical a) v) .PC (sequentialTarget b 29)

theorem stored_other (p : Mapping) (b a : Address) (v : Byte) (t : Machine)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (stored p b a v t).regs.get? r = t.regs.get? r := by
  rw [stored,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem storeName (e : Boundary c p s) (l : Live c p s t 29) {a : Word} {v : Byte}
    (field : c.target a) (ptr : t.regs.get? .x16 = some a)
    (value : t.regs.get? .x17 = some (v.setWidth 64)) :
    let n := stored p c.base a v t
    Edge c 29 t n ∧ Live c p s n 30 ∧ SameOn p t n c.name := by
  let m := prepared c.base 29 t
  have ready : Stable p s m := l.stable.put .nextPC _ rfl
  have dest := reg16 m _ ((prepare_read (by decide)).trans ptr)
  have src := reg17 m _ ((prepare_read (by decide)).trans value)
  have grant := MsPut.RISCV64.byteStoreRAM ((v.setWidth 64).truncate 8)
    (e.putByte m ready a field) dest (BitVec.add_zero a)
  have effect := execute_store_byte m _ _ _ _ 0 src grant
  have low : (v.setWidth 64).truncate 8 = v := by simp
  rw [low] at effect
  have ok : c.owned a := .inr field
  have st : Stable p s (patchByte m (p.physical a) v) :=
    ⟨ready.registers,ready.tags,ready.effects,ready.cycles,ready.choices,
     ready.ordinary.trans (RAMFrame.insert (e.ordinary _ ok) _)⟩
  have apart (x : Word) (hx : c.protected x) := view_patch_peer p m _ x v (e.apart a ok x hx)
  refine ⟨l.step e effect (read_put _ _ _),⟨st.put .PC _ rfl,?_,?_⟩,?_⟩
  · intro k hk
    have len : image.length ≤ executableExtent := by decide +kernel
    exact (apart _ (.inl (region_contains_offset _ e.textValid k (Nat.lt_of_lt_of_le hk len)))).trans
      (l.loaded k hk)
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ 29 30 rfl))
  · exact fun x hx => apart _ (.inr (.inl hx))


end Libp2p.PeerTopic.RISCV64
