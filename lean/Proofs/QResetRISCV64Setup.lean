import Proofs.QResetRISCV64Locality
import Proofs.ConnHandleRISCV64Registers

noncomputable section

namespace Libp2p.QReset.RISCV64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside)
open VarintLength.RISCV64 (patchWord)

variable [placement : Placement]

theorem prepare_read {base : Address} {i : Fin 21} {s : Machine}
    {reg : Register} (apart : reg ≠ .nextPC) :
    (prepare base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ apart

inductive Prefix (c : Call) (p : Mapping) : List (Fin 21) → Machine → Machine → Prop
  | nil (s : Machine) : Prefix c p [] s s
  | cons : ClosedStep c p i s t → Prefix c p is t u → Prefix c p (i :: is) s u

theorem Prefix.append {c : Call} {p : Mapping} {is js : List (Fin 21)} {s t u : Machine}
    (before : Prefix c p is s t) (after : Prefix c p js t u) : Prefix c p (is ++ js) s u := by
  induction before with
  | nil => exact after
  | cons edge _ ih => exact .cons edge (ih after)

theorem pc_next (base : Address) (i j : Fin 21) (eq : sequential 0 i = sitePC 0 j) :
    sequential base i = sitePC base j := by
  change (base + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    base + BitVec.ofNat 64 (siteAt j).offset
  change (0#64 + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    0#64 + BitVec.ofNat 64 (siteAt j).offset at eq
  rw [BitVec.zero_add, BitVec.zero_add] at eq
  rw [BitVec.add_assoc, eq]

structure Active (c : Call) (p : Mapping) (s t : Machine) (i : Fin 21) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base i)
  stack : t.regs.get? .x2 = some c.frameBase

theorem Active.ready {c : Call} {p : Mapping} {s t : Machine} {i : Fin 21}
    (b : Entry c p s) (a : Active c p s t i) : FetchContext (p.view t) t c.base i :=
  b.ready a.stable a.loaded i a.pc

theorem Active.register {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 21}
    (a : Active c p s t i) (reg : Register) (word : RegisterType reg)
    (allow : volatile reg = true) (notSp : .x2 ≠ reg) (next : sequential 0 i = sitePC 0 j) :
    Active c p s (advanceRegister c.base i t reg word) j := by
  refine ⟨advance_stable a.stable _ _ reg word allow, a.loaded.memory rfl, ?_, ?_⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))
  · rw [advanceRegister, read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ notSp,
      prepare_read (by decide)]
    exact a.stack

theorem Active.write {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 21}
    (b : Entry c p s) (a : Active c p s t i) (slot : Nat)
    (src : regidx) (imm : BitVec 12) (word : Address)
    (inst : (siteAt i).scalar = .STORE (imm, src, r 2, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (address : c.frameBase + imm.signExtend 64 = c.slot slot)
    (access : c.slotWord (c.slot slot)) (alignment : slot % 8 = 0)
    (obs : observed c i t = wrapperEvent c i)
    (next : sequential 0 i = sitePC 0 j) :
    let u := storeAdvanced p c.base i t (c.slot slot) word
    ClosedStep c p i t u ∧ Active c p s u j := by
  have aligned := aligned_offset c.frameBase slot (frame_aligned b.stackAligned b.stackFits) alignment
  have allowed : c.writable (c.slot slot) := .inl access
  have ptr : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits (r 2)).run m = .ok c.frameBase m := by
    intro m same
    exact ConnHandle.RISCV64.read_x2 m _ (by rw [same, prepare_read (by decide)]; exact a.stack)
  obtain ⟨_, stable, loaded⟩ := b.store a.stable a.loaded i a.pc src (r 2) imm word c.frameBase
    (c.slot slot) inst (carrier _ rfl) (ptr _ rfl) address allowed aligned
  refine ⟨b.closeStore a.stable a.loaded i a.pc src (r 2) imm word c.frameBase (c.slot slot)
    allowed inst carrier ptr address aligned obs, ⟨stable, loaded, ?_, ?_⟩⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))
  · change (put (prepare c.base i t) .PC (sequential c.base i)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide), prepare_read (by decide)]
    exact a.stack

theorem Active.load {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 21}
    (b : Entry c p s) (a : Active c p s t i)
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg)
    (imm : BitVec 12) (pointer address value : Address)
    (index : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (alignment : address.toNat % 8 = 0)
    (actual : mappedBytes (p.view t) address 8 = value)
    (loan : ∃ region ∈ c.regions, Span region address 8)
    (write : ∀ m word, (wX_bits dst word).run m = .ok () (put m reg (castWord word)))
    (notNext : .nextPC ≠ reg) (notSp : .x2 ≠ reg) (volatileReg : volatile reg = true)
    (obs : observed c i t = wrapperEvent c i)
    (next : sequential 0 i = sitePC 0 j) :
    let u := advanceRegister c.base i t reg (castWord value)
    ClosedStep c p i t u ∧ Active c p s u j := by
  have ran := b.closeLoad a.stable a.loaded i a.pc src dst reg castWord imm pointer address value index carrier
    allowed effective alignment actual loan write notNext volatileReg obs
  exact ⟨ran, a.register reg _ volatileReg notSp next⟩

theorem advance_known (base : Address) (i : Fin 21) (s : Machine) (reg : Register)
    (v : RegisterType reg) (apart : reg ≠ .PC) :
    (advanceRegister base i s reg v).regs.get? reg = some v := by
  rw [advanceRegister, read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem advance_other (base : Address) (i : Fin 21) (s : Machine) (reg other : Register)
    (v : RegisterType reg) (pc : other ≠ .PC) (next : other ≠ .nextPC) (changed : other ≠ reg) :
    (advanceRegister base i s reg v).regs.get? other = s.regs.get? other := by
  rw [advanceRegister, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ changed]
  exact prepare_read next

theorem store_other (p : Mapping) (base : Address) (i : Fin 21) (s : Machine)
    (a word : Address) (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (storeAdvanced p base i s a word).regs.get? reg = s.regs.get? reg := by
  rw [storeAdvanced, read_put_other _ _ _ _ pc]
  change (prepare base i s).regs.get? reg = _
  exact prepare_read next

theorem initial {c : Call} {p : Mapping} {s : Machine} (b : Entry c p s) (loaded : Loaded c p s) :
    let t := advanceRegister c.base 0 s .x2 c.frameBase
    ClosedStep c p 0 s t ∧ Active c p s t 1 := by
  have atStart : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base + 0#64)
    rw [BitVec.add_zero]
    exact b.pc
  have edge := b.closeRegister (Stable.refl p s) loaded 0 atStart .x2 c.frameBase rfl
    (fun u regs _ start => by
      apply start.write_register .x2 _ (by decide)
      have old : (prepare c.base 0 u).regs.get? .x2 = some c.stack := by
        rw [prepare_read (by decide), regs]
        exact b.stackReg
      have sp : c.frameBase = c.stack + (-48#64) := (BitVec.add_neg_eq_sub (x := c.stack) (y := 48#64)).symm
      rw [sp]
      exact MplexHeader.RISCV64.execute_stack_adjust (prepare c.base 0 u) c.stack (-48#12) old)
  refine ⟨edge,
    ⟨advance_stable (Stable.refl p s) _ 0 .x2 _ rfl, loaded.memory rfl, ?_, ?_⟩⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ 0 1 rfl))
  · change (put (put (prepare c.base 0 s) .x2 c.frameBase) .PC (sequential c.base 0)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _

end Libp2p.QReset.RISCV64
