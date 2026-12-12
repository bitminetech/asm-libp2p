import Proofs.OnAppScoreRISCV64Locality

noncomputable section

namespace Libp2p.OnAppScore.RISCV64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open ConnHandle.RISCV64 (read_x1 read_x2 read_x5 read_x10 read_x11 write_x5 write_x11)
open ShellSize.RISCV64 (execute_add execute_addi)
open MplexHeader.RISCV64 (Outside)
open VarintLength.RISCV64 (patchWord)

variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

inductive Prefix (c : Call) (p : Mapping) (original : Machine) : List (Fin 17) → Machine → Machine → Prop
  | nil (s : Machine) : Prefix c p original [] s s
  | cons : ClosedStep c p original i s t → Prefix c p original is t u → Prefix c p original (i :: is) s u

theorem Prefix.append {original : Machine} {c : Call} {p : Mapping} {is js : List (Fin 17)} {s t u : Machine}
    (before : Prefix c p original is s t) (after : Prefix c p original js t u) : Prefix c p original (is ++ js) s u := by
  induction before with
  | nil => exact after
  | cons edge _ ih => exact .cons edge (ih after)

omit peerPlacement in
theorem pc_next (base : Address) (i j : Fin 17) (eq : sequential 0 i = sitePC 0 j) :
    sequential base i = sitePC base j := by
  change (base + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    base + BitVec.ofNat 64 (siteAt j).offset
  change (0#64 + BitVec.ofNat 64 (siteAt i).offset) + BitVec.ofNat 64 (siteAt i).encoding.width =
    0#64 + BitVec.ofNat 64 (siteAt j).offset at eq
  rw [BitVec.zero_add, BitVec.zero_add] at eq
  rw [BitVec.add_assoc, eq]

structure Active (c : Call) (p : Mapping) (s t : Machine) (i : Fin 17) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  pc : t.regs.get? .PC = some (sitePC c.base i)
  stack : t.regs.get? .x2 = some c.frame

theorem Active.ready {c : Call} {p : Mapping} {s t : Machine} {i : Fin 17}
    (b : Boundary c p s) (a : Active c p s t i) : FetchContext (p.view t) t c.base i :=
  b.ready a.stable a.loaded i a.pc

theorem Active.register {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 17}
    (a : Active c p s t i) (reg : Register) (word : RegisterType reg)
    (allow : volatile reg = true) (notSp : .x2 ≠ reg) (next : sequential 0 i = sitePC 0 j) :
    Active c p s (advanceRegister c.base i t reg word) j := by
  refine ⟨advance_stable a.stable _ _ reg word allow, a.loaded.memory rfl, ?_, ?_⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ _ _ next))
  · rw [advanceRegister, read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ notSp,
      prepare_read (by decide)]
    exact a.stack

omit peerPlacement in
theorem advance_known (base : Address) (i : Fin 17) (s : Machine) (reg : Register)
    (v : RegisterType reg) (apart : reg ≠ .PC) :
    (advanceRegister base i s reg v).regs.get? reg = some v := by
  rw [advanceRegister, read_put_other _ _ _ _ apart]
  exact read_put _ _ _

omit peerPlacement in
theorem advance_other (base : Address) (i : Fin 17) (s : Machine) (reg other : Register)
    (v : RegisterType reg) (pc : other ≠ .PC) (next : other ≠ .nextPC) (changed : other ≠ reg) :
    (advanceRegister base i s reg v).regs.get? other = s.regs.get? other := by
  rw [advanceRegister, read_put_other _ _ _ _ pc, read_put_other _ _ _ _ changed]
  exact prepare_read next

omit peerPlacement in
theorem store_other (p : Mapping) (base : Address) (i : Fin 17) (s : Machine)
    (a word : Address) (reg : Register) (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (storeAdvanced p base i s a word).regs.get? reg = s.regs.get? reg := by
  rw [storeAdvanced, read_put_other _ _ _ _ pc]
  change (prepare base i s).regs.get? reg = _
  exact prepare_read next

theorem Active.load {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 17}
    (b : Boundary c p s) (a : Active c p s t i) (src dst : regidx) (reg : Register)
    (castWord : Address → RegisterType reg) (imm : BitVec 12) (pointer address value : Address)
    (instruction : (siteAt i).scalar = .LOAD (imm, src, dst, false, 8))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok pointer m)
    (allowed : c.readable address) (effective : pointer + imm.signExtend 64 = address)
    (aligned : address.toNat % 8 = 0) (actual : mappedBytes (p.view t) address 8 = value)
    (write : ∀ m word, (wX_bits dst word).run m = .ok () (put m reg (castWord word)))
    (notNext : .nextPC ≠ reg) (notSp : .x2 ≠ reg) (allow : volatile reg = true)
    (obs : observed c.base i t = wrapperEvent c p s i) (next : sequential 0 i = sitePC 0 j) :
    let u := advanceRegister c.base i t reg (castWord value)
    ClosedStep c p s i t u ∧ Active c p s u j :=
  ⟨b.closeLoad a.stable a.loaded i a.pc src dst reg castWord imm pointer address value
    instruction carrier allowed effective aligned actual write notNext obs,
    a.register reg _ allow notSp next⟩

theorem Active.store {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 17}
    (b : Boundary c p s) (a : Active c p s t i)
    (src base : regidx) (imm : BitVec 12) (word ptr address : Address)
    (authorized : c.writable p s address) (aligned : address.toNat % 8 = 0)
    (instruction : (siteAt i).scalar = .STORE (imm, src, base, 8))
    (content : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (pointer : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits base).run m = .ok ptr m)
    (effective : ptr + imm.signExtend 64 = address)
    (obs : observed c.base i t = wrapperEvent c p s i) (next : sequential 0 i = sitePC 0 j) :
    let u := storeAdvanced p c.base i t address word
    ClosedStep c p s i t u ∧ Active c p s u j := by
  have closed := b.closeStore a.stable a.loaded i a.pc src base imm word ptr address
    authorized instruction content pointer effective aligned obs
  obtain ⟨_,st,loaded⟩ := b.store a.stable a.loaded i a.pc src base imm word ptr address
    instruction (content _ rfl) (pointer _ rfl) effective authorized aligned
  refine ⟨closed,⟨st,loaded,(read_put _ _ _).trans (congrArg some (pc_next _ _ _ next)),?_⟩⟩
  exact (store_other p c.base i t address word .x2 (by decide) (by decide)).trans a.stack

theorem Active.writeFrame {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 17}
    (b : Boundary c p s) (a : Active c p s t i)
    (src : regidx) (slot : Fin 4) (imm : BitVec 12) (word : Address)
    (instruction : (siteAt i).scalar = .STORE (imm, src, r 2, 8))
    (content : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok word m)
    (effective : c.frame + imm.signExtend 64 = c.frame + BitVec.ofNat 64 (8 * slot.val))
    (obs : observed c.base i t = wrapperEvent c p s i) (next : sequential 0 i = sitePC 0 j) :
    let address := c.frame + BitVec.ofNat 64 (8 * slot.val)
    let u := storeAdvanced p c.base i t address word
    ClosedStep c p s i t u ∧ Active c p s u j :=
  a.store b src (r 2) imm word c.frame _ (.inl (frame_word c slot))
    (aligned_word b.stackAligned (frame_word c slot)) instruction content
    (fun m regs => read_x2 m _ (by rw [regs,prepare_read (by decide)]; exact a.stack))
    effective obs next

theorem Active.addi {c : Call} {p : Mapping} {s t : Machine} {i j : Fin 17}
    (b : Boundary c p s) (a : Active c p s t i) (src dst : regidx) (reg : Register)
    (castWord : Address → RegisterType reg) (imm : BitVec 12) (v : Address)
    (instruction : (siteAt i).scalar = .ITYPE (imm,src,dst,.ADDI))
    (carrier : ∀ m, m.regs = (prepare c.base i t).regs → (rX_bits src).run m = .ok v m)
    (effect : ∀ m word, (wX_bits dst word).run m = .ok () (put m reg (castWord word)))
    (notNext : .nextPC ≠ reg) (notSp : .x2 ≠ reg) (allow : volatile reg = true)
    (obs : observed c.base i t = wrapperEvent c p s i) (next : sequential 0 i = sitePC 0 j) :
    let word := v + imm.signExtend 64
    let u := advanceRegister c.base i t reg (castWord word)
    ClosedStep c p s i t u ∧ Active c p s u j := by
  refine ⟨b.closeRegister a.stable a.loaded i a.pc reg _ obs ?_,
    a.register reg _ allow notSp next⟩
  intro m regs _ ready
  have same : (prepare c.base i m).regs = (prepare c.base i t).regs := by
    unfold prepare Discv5.RISCV64.LinuxRAM.put
    change _ = _
    rw [regs]
  apply ready.write_register _ _ notNext
  rw [instruction]
  exact execute_addi _ _ src dst imm v (carrier _ same) (effect _ _)

theorem initial {c : Call} {p : Mapping} {s : Machine} (b : Boundary c p s) (loaded : Loaded c p s) :
    let t := advanceRegister c.base 0 s .x2 c.frame
    ClosedStep c p s 0 s t ∧ Active c p s t 1 := by
  have atStart : s.regs.get? .PC = some (sitePC c.base 0) := by
    change s.regs.get? .PC = some (c.base + 0#64)
    rw [BitVec.add_zero]
    exact b.pc
  have edge := b.closeRegister (Stable.refl p s) loaded 0 atStart .x2 c.frame rfl
    (fun _ regs _ start => by
      have ready := stack_enter start (by rw [regs]; exact b.stackPtr)
      have address : c.sp + (-32#64) = c.frame := by rw [Call.frame,BitVec.sub_eq_add_neg]
      rw [address] at ready
      exact ready)
  refine ⟨edge,⟨advance_stable (Stable.refl p s) _ 0 .x2 _ rfl,loaded.memory rfl,?_ ,?_⟩⟩
  · exact (read_put _ _ _).trans (congrArg some (pc_next _ 0 1 rfl))
  · exact advance_known c.base 0 s .x2 c.frame (by decide)

omit placement peerPlacement in
theorem read_x6 (s : Machine) (word : Address) (known : s.regs.get? .x6 = some word) :
    (rX_bits (r 6)).run s = .ok word s := by
  simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,WakeAt.RISCV64.run_read s .x6 word known]

omit placement peerPlacement in
theorem read_x7 (s : Machine) (word : Address) (known : s.regs.get? .x7 = some word) :
    (rX_bits (r 7)).run s = .ok word s := by
  simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,WakeAt.RISCV64.run_read s .x7 word known]

omit placement peerPlacement in
theorem write_x6 (s : Machine) (word : Address) :
    (wX_bits (r 6) word).run s = .ok () (put s .x6 word) := rfl

omit placement peerPlacement in
theorem write_x7 (s : Machine) (word : Address) :
    (wX_bits (r 7) word).run s = .ok () (put s .x7 word) := rfl

omit placement peerPlacement in
theorem write_x10 (s : Machine) (word : Address) :
    (wX_bits (r 10) word).run s = .ok () (put s .x10 word) := rfl

omit placement peerPlacement in
theorem write_x12 (s : Machine) (word : Address) :
    (wX_bits (r 12) word).run s = .ok () (put s .x12 word) := rfl

end Libp2p.OnAppScore.RISCV64
