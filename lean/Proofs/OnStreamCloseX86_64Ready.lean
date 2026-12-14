import Proofs.SlotX86_64Steps
import Proofs.OnStreamCloseX86_64Segments
import Proofs.OnStreamCloseReference
import Requirements.OnStreamCloseX86_64Equal

namespace Libp2p.OnStreamClose.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

structure Ready (base : Val) (s : Cpu) (q : Request) (m : Mem) : Prop where
  code : ImageLoaded base m
  link : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  outside : ∀ a, ¬Libp2p.VarintPut.X86_64.Region s.regs.rdi q.extent a → m.read a = s.mem.read a

theorem Ready.update {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m n : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q)
    (same : ∀ a, ¬Libp2p.VarintPut.X86_64.Region s.regs.rdi q.extent a → n.read a = m.read a) :
    Ready base s q n := by
  constructor
  · unfold ImageLoaded
    rw [← r.code]
    unfold memoryImage
    apply List.map_congr_left
    intro i inside
    apply congrArg UInt8.ofBitVec
    exact same _ (fun h => (entry.separate _ h).1 ⟨i,List.mem_range.mp inside,rfl⟩)
  · rw [← r.link]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    exact same _ (fun h => (entry.separate _ h).2.2 ⟨i,hi,rfl⟩)
  · exact fun a h => (same a h).trans (r.outside a h)

theorem Ready.size {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem}
    (r : Ready base s q m) (entry : Boundary rights base s q) (inside : inTable q) :
    Ready base s q (m.writeSize .q (record s.regs.rdi q + 24#64) (pending q)) := by
  apply r.update entry
  intro a h
  apply patchOutside
  rintro ⟨i,hi,eq⟩
  have limit := (slot_bound entry.valid inside).2.2
  apply h
  refine ⟨slot q + 24 + i,by omega,?_⟩
  simpa [record,BitVec.ofNat_add,BitVec.add_assoc] using eq

theorem eqFlag (f : Flags) (a b : Val) :
    Cc.eval .e (Flags.sub .q a b f) = decide (a = b) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Value.isZero, Flags.subResult,
    ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_iff_eq_add]
  change a = 0#64 + b ↔ a = b
  rw [BitVec.zero_add]


theorem neFlag (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) := by
  change (!Cc.eval .e (Flags.sub .q a b f)) = _
  rw [eqFlag]


theorem logic_e (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .e (Flags.logic .q a af f) = decide (a = 0#64) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

theorem logic_ne (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .ne (Flags.logic .q a af f) = !decide (a = 0#64) := by
  change (!Cc.eval .e (Flags.logic .q a af f)) = _
  rw [logic_e]

theorem aeFlag (f : Flags) (a b : Val) :
    Cc.eval .ae (Flags.sub .q a b f) = !decide (a < b) :=
  Slot.X86_64.compare_aboveEq { (default : Cpu) with flags := f } a b 2

theorem ne32Flag (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .d a b f) = !(Slot.low32 a == Slot.low32 b) :=
  Slot.X86_64.compare_ne { (default : Cpu) with flags := f } a b 3

theorem shiftFlag (a : Val) (f : Flags) (cf ofl af : Bool) :
    Cc.eval .e (Flags.shiftFlags .shr .q a (Slot.high32 a) 32 cf ofl af f) =
      (Slot.high32 a == 0#64) := by
  change (Flags.shiftFlags .shr .q a (Slot.high32 a) 32 cf ofl af f).zf = _
  unfold Flags.shiftFlags
  change Value.isZero .q (Slot.high32 a) = _
  simp [Value.isZero]

theorem twice (a : Val) : Slot.low32 (Slot.low32 a) = Slot.low32 a := by
  unfold Slot.low32
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]

open Libp2p.Slot (low32 high32 low32_nat high32_nat)
theorem low_high (word : Word) : low32 (high32 word) = high32 word := by
  apply BitVec.eq_of_toNat_eq
  rw [low32_nat, Slot.Handle.index, high32_nat, Slot.Handle.generation]
  apply Nat.mod_eq_of_lt
  have h := word.isLt
  omega

theorem record_eq (state : Word) (q : Request) :
    state + BitVec.ofNat 64 (slot q) = record state q := rfl

end Libp2p.OnStreamClose.X86_64
