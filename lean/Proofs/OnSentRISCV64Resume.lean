import Proofs.OnSentRISCV64Memory

noncomputable section

namespace Libp2p.OnSent.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside physicalApart mapped_saved_word mapped_outside_word)
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset applyPeerWrites)

set_option maxRecDepth 200000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

theorem imageAfter {c : Call} {p : Mapping} {s t u : Machine}
    (b : Entry c p s) (image : Loaded c p t)
    (frame : Outside p t u [c.lookup.frame, c.lookup.out]) : Loaded c p u := by
  have same (reg : Region) (apart : physicalApart p c.frame reg)
      (a : Address) (code : reg.Contains a) : (p.view u).byteAt a = (p.view t).byteAt a := by
    change (u.mem[(p.physical a).toNat]?).getD 0 = (t.mem[(p.physical a).toNat]?).getD 0
    rw [frame (p.physical a)]
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rintro ⟨v, inside, same⟩
    rcases member with rfl | rfl
    · exact apart v (nestedFrameContains inside) a code same
    · exact apart v (resultContains b inside) a code same
  constructor
  · intro i hi
    rw [same c.text b.frameText (c.base + BitVec.ofNat 64 i) (region_contains_offset _ b.textValid i (by
      rw [image_length] at hi; change i < 64; omega))]
    exact image.wrapper i hi
  · intro i hi
    rw [same c.lookupText b.frameLookup (c.lookup.base + BitVec.ofNat 64 i) (region_contains_offset _ b.lookupValid i (by
      rw [Conn.RISCV64.image_length] at hi; change i < 40; omega))]
    exact image.lookup i hi
  · intro i hi
    have length : Slot.RISCV64.image.length ≤ Slot.RISCV64.executableExtent := by decide +kernel
    rw [same c.slotText b.frameSlot (c.lookup.leafPC + BitVec.ofNat 64 i) (region_contains_offset _ b.slotValid i (by
      change i < Slot.RISCV64.executableExtent; omega))]
    exact image.slot i hi

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 24}

theorem stackLoad (b : Entry c p s) (a : AtSite c p s t i) (saved : Saved c p s t)
    (k : Fin 8) (reg : Register) (word : Address) (cast : Address → RegisterType reg)
    (dest : regidx) (d : BitVec 12)
    (shape : (siteAt i).scalar = .LOAD (d, .Regidx 2, dest, false, 8))
    (effective : c.stackWord 32 + d.signExtend 64 = c.stackWord (8 * k.val))
    (value : mappedBytes (p.view t) (c.stackWord (8 * k.val)) 8 = word)
    (write : ∀ m : Machine, (wX_bits dest word).run m = .ok () (put m reg (cast word)))
    (different : .nextPC ≠ reg) (obs : observed c i t = expected c p s i) :
    ClosedStep c p s i t (advanceRegister c.base i t reg (cast word)) :=
  ClosedStep.load b a.stable a.loaded i a.pc reg word cast different (.Regidx 2) dest d shape
    _ _ effective (slot_read c k) (slotAlign b _ (by omega)) value (slot_loan b k)
    (fun m eq => read2 m _ (read_prepared eq (by decide) saved.sp)) write obs

theorem stackPlus (c : Call) (i j : Nat) :
    c.stackWord i + BitVec.ofNat 64 j = c.stackWord (i+j) := by
  unfold Call.stackWord
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem resume (b : Entry c p s) (call : CallReady c p s t) (stable : Stable p s u)
    (pc : u.regs.get? .PC = some (sequential c.base 6))
    (sp : u.regs.get? .x2 = some c.lookup.stack)
    (value : mappedBytes (p.view u) (c.stackWord 48) 8 = BitVec.ofNat 64 (c.offset p s))
    (frame : Outside p t u [c.lookup.frame, c.lookup.out]) :
    ∃ v, ClosedStep c p s 7 u v ∧ AtSite c p s v 8 ∧ Saved c p s v ∧
      v.regs.get? .x7 = some (BitVec.ofNat 64 (c.offset p s)) := by
  have init : AtSite c p s u 7 :=
    ⟨stable, imageAfter b call.loaded frame, pc.trans (congrArg some (next_pc c.base 6 7 rfl))⟩
  have saved := savedCall b call sp frame
  let v := advanceRegister c.base 7 u .x7 (BitVec.ofNat 64 (c.offset p s))
  refine ⟨v, stackLoad b init saved 6 .x7 _ id (.Regidx 7) 16 rfl (stackPlus c 32 16)
    value (fun _ => rfl) (by decide) ?_, init.register _ _ rfl rfl,
    saved.register _ (by decide), updated _ (by decide)⟩
  simp only [observed, expected, saved.sp, Option.map_some]
  exact congrArg (fun x => Observation.mk _ _ (some (x, (8 : Nat)))) (stackPlus c 32 16)

end Libp2p.OnSent.RISCV64
