import Proofs.AppStreamRISCV64Locality
import Proofs.StreamRISCV64Setup

noncomputable section

namespace Libp2p.AppStream.RISCV64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1000000
set_option linter.unusedSectionVars false

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 read_x10 read_x11 write_x5 write_x11)
open ShellSize.RISCV64 (execute_add execute_addi)
open MplexHeader.RISCV64 (Outside)
open VarintLength.RISCV64 (patchWord)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]

inductive Prefix (c : Call) (p : Mapping) (slot : Nat) : List (Fin 23) → Machine → Machine → Prop
  | nil (s : Machine) : Prefix c p slot [] s s
  | cons : ClosedStep c p slot i s t → Prefix c p slot is t u → Prefix c p slot (i :: is) s u

theorem Prefix.append {slot : Nat} {c : Call} {p : Mapping} {is js : List (Fin 23)} {s t u : Machine}
    (before : Prefix c p slot is s t) (after : Prefix c p slot js t u) : Prefix c p slot (is ++ js) s u := by
  induction before with
  | nil => exact after
  | cons edge _ ih => exact .cons edge (ih after)

theorem pc_next (base : Address) (i j : Fin 23) (eq : sequential 0 i = sitePC 0 j) :
    sequential base i = sitePC base j := by
  change (base + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    base + BitVec.ofNat 64 (siteAt j).offset
  change (0#64 + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    0#64 + BitVec.ofNat 64 (siteAt j).offset at eq
  rw [BitVec.zero_add, BitVec.zero_add] at eq
  rw [BitVec.add_assoc, eq]

theorem prepare_read {base : Address} {s : Machine} {i : Fin 23} {reg : Register}
    (other : reg ≠ .nextPC) :
    (prepare base i s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ other

structure Active (c : Call) (p : Mapping) (s t : Machine) (i : Fin 23) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base i)
  stack : t.regs.get? .x2 = some c.frameBase

theorem Active.ready {c : Call} {p : Mapping} {s t : Machine} {i : Fin 23}
    (b : Boundary c p s) (a : Active c p s t i) : FetchContext (p.view t) t c.base i :=
  b.ready a.stable a.loaded i a.pc

theorem Active.register {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 23}
    (a : Active c p s t i) (reg : Register) (word : RegisterType reg)
    (allow : volatile reg = true) (notSp : .x2 ≠ reg) (next : sequential 0 i = sitePC 0 j) :
    Active c p s (advanceRegister c.base i t reg word) j := by
  refine ⟨advance_stable a.stable _ _ reg word allow, a.loaded.memory rfl, ?_, ?_⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))
  · rw [advanceRegister, read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ notSp,
      prepare_read (by decide)]
    exact a.stack

theorem Active.write {slot : Nat} {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 23}
    (b : Boundary c p s) (a : Active c p s t i) (off : Nat) (frame : c.frameWord (c.slot off))
    (aligned : (c.slot off).toNat % 8 = 0)
    (src : regidx) (imm : BitVec 12) (word : Address)
    (inst : (siteAt i).scalar = .STORE (imm, src, r 2, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (address : c.frameBase + imm.signExtend 64 = c.slot off)
    (obs : observed c.base i t = wrapperEvent c slot i)
    (next : sequential 0 i = sitePC 0 j) :
    let u := storeAdvanced p c.base i t (c.slot off) word
    ClosedStep c p slot i t u ∧ Active c p s u j ∧ Outside p t u [c.wholeFrame, c.out] := by
  obtain ⟨_, stable, loaded⟩ := b.store a.stable a.loaded i a.pc src imm word (c.slot off) inst (carrier _ rfl)
    a.stack address frame aligned
  have closed := b.closeStore a.stable a.loaded i a.pc src imm word (c.slot off) frame
    inst carrier a.stack address aligned obs
  refine ⟨closed, ⟨stable, loaded, ?_, ?_⟩, ?_⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))
  · change (put (prepare c.base i t) .PC (sequential c.base i)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide), prepare_read (by decide)]
    exact a.stack

  · intro q excluded
    have away : ∀ j < 8, p.physical (c.slot off) + BitVec.ofNat 64 j ≠ q := by
      intro j hj h
      apply excluded c.wholeFrame (by simp)
      refine ⟨_, b.frameSpan frame j hj, ?_⟩
      rw [b.contiguous (c.slot off) (.inl frame) j hj]
      exact h
    exact ShellPollSet.RISCV64.patchWord_outside _ _ _ _ (fun j hj eq => away j hj eq.symm)

theorem Active.load {slot : Nat} {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 23}
    (b : Boundary c p s) (a : Active c p s t i)
    (src dst : regidx) (reg : Register) (castWord : Address → RegisterType reg)
    (imm : BitVec 12) (pointer address value : Address)
    (index : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (alignment : address.toNat % 8 = 0)
    (actual : mappedBytes (p.view t) address 8 = value)
    (loan : ∃ region ∈ c.loans, Span region address 8)
    (write : ∀ m word, (wX_bits dst word).run m = .ok () (put m reg (castWord word)))
    (notNext : .nextPC ≠ reg) (notSp : .x2 ≠ reg) (volatileReg : volatile reg = true)
    (obs : observed c.base i t = wrapperEvent c slot i)
    (next : sequential 0 i = sitePC 0 j) :
    let u := advanceRegister c.base i t reg (castWord value)
    ClosedStep c p slot i t u ∧ Active c p s u j := by
  have ran := b.closeLoad a.stable a.loaded i a.pc src dst reg castWord imm pointer address value index carrier
    allowed effective alignment actual loan write notNext volatileReg obs
  exact ⟨ran, a.register reg _ volatileReg notSp next⟩

theorem advance_known (base : Address) (i : Fin 23) (s : Machine) (reg : Register)
    (v : RegisterType reg) (apart : reg ≠ .PC) :
    (advanceRegister base i s reg v).regs.get? reg = some v := by
  rw [advanceRegister, read_put_other _ _ _ _ apart]
  exact read_put _ _ _

theorem advance_other (base : Address) (i : Fin 23) (s : Machine) (reg other : Register)
    (v : RegisterType reg) (pc : other ≠ .PC) (next : other ≠ .nextPC) (changed : other ≠ reg) :
    (advanceRegister base i s reg v).regs.get? other = s.regs.get? other := by
  rw [advanceRegister, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ changed]
  exact prepare_read next

theorem store_other (p : Mapping) (base : Address) (i : Fin 23) (s : Machine)
    (a word : Address) (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (storeAdvanced p base i s a word).regs.get? reg = s.regs.get? reg := by
  rw [storeAdvanced, read_put_other _ _ _ _ pc]
  change (prepare base i s).regs.get? reg = _
  exact prepare_read next

theorem initial {slot : Nat} {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) (loaded : Loaded c p s) :
    let t := advanceRegister c.base 0 s .x2 c.frameBase
    ClosedStep c p slot 0 s t ∧ Active c p s t 1 := by
  have atStart : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base + 0#64)
    rw [BitVec.add_zero]
    exact b.pc
  have edge := b.closeRegister (slot := slot) (Stable.refl p s) loaded 0 atStart .x2 c.frameBase rfl
    (fun _ regs _ start => by
      have addr : c.frameBase = c.stack + (-32#64) := BitVec.sub_eq_add_neg _ _
      rw [addr]
      exact stack_enter start (by rw [regs]; exact b.stackPtr))
  refine ⟨edge,
    ⟨advance_stable (Stable.refl p s) _ 0 .x2 _ rfl, loaded.memory rfl, ?_, ?_⟩⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ 0 1 rfl))
  · change (put (put (prepare c.base 0 s) .x2 c.frameBase) .PC (sequential c.base 0)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact read_put _ _ _


omit placement inner in
private theorem read_x12 (s : Machine) (word : Address) (known : s.regs.get? .x12 = some word) :
    (rX_bits (r 12)).run s = .ok word s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 word known]

end Libp2p.AppStream.RISCV64
