import Proofs.AppStreamX86_64Call
import Proofs.StreamX86_64Properties

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

variable [Placement] [Stream.X86_64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

theorem apartOffsets (base : Val) (i j : Nat) (smallI : i + 8 < 2^64)
    (smallJ : j + 8 < 2^64) (separated : i + 8 ≤ j ∨ j + 8 ≤ i) :
    Disjoint (base + BitVec.ofNat 64 i) 8 (base + BitVec.ofNat 64 j) 8 := by
  intro a own other
  obtain ⟨x, hx, ex⟩ := own
  obtain ⟨y, hy, ey⟩ := other
  have same : BitVec.ofNat 64 (i + x) = BitVec.ofNat 64 (j + y) := by
    apply (BitVec.add_right_inj base).mp
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using ex.symm.trans ey
  have natural := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i + x < 2^64 by omega),
    Nat.mod_eq_of_lt (show j + y < 2^64 by omega)] at natural
  omega

theorem nestedMemory {base : Val} {s mid : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid)
    {p : Val} {n : Nat} (outside : Disjoint p n (wholeFrame s) 64)
    (result : Disjoint p n (resultSlot s) 8) :
    Agree mid.mem (staged base s 5).mem p n := by
  intro a here
  rw [called.mem, invoke_staged e]
  apply Stream.X86_64.outside
  · rw [nested_stack]
    exact outside a here
  · exact result a here

theorem midAgree {base : Val} {s mid : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid)
    {p : Val} {n : Nat} (outside : Disjoint p n (wholeFrame s) 136) :
    Agree mid.mem s.mem p n := by
  have frame : Disjoint p n (wholeFrame s) 64 := by
    rintro a own ⟨i, hi, ea⟩
    exact outside a own ⟨i, by omega, ea⟩
  have result : Disjoint p n (resultSlot s) 8 := by
    rw [resultAddress]
    exact fun a own h => outside a own (subspan (offset := 120) (size := 8) (by decide) h)
  intro a own
  exact (nestedMemory e called frame result a own).trans (stagedMemoryAgree outside a own)

theorem protectedUpper (s : Cpu) (off : Nat) (bound : 64 ≤ off) (fits : off + 8 < 2^64) :
    Disjoint (wholeFrame s + BitVec.ofNat 64 off) 8 (wholeFrame s) 64 := by
  intro a own lower
  obtain ⟨i, hi, ei⟩ := own
  obtain ⟨j, hj, ej⟩ := lower
  have same : BitVec.ofNat 64 (off + i) = BitVec.ofNat 64 j := by
    apply (BitVec.add_right_inj (wholeFrame s)).mp
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using ei.symm.trans ej
  have natural := congrArg BitVec.toNat same
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] at natural
  omega

theorem spillLocations (s : Cpu) :
    frame s + 32 = wholeFrame s + 104#64 ∧ frame s + 40 = wholeFrame s + 112#64 ∧
    s.regs.rsp = wholeFrame s + 128#64 := by
  constructor
  · rw [frame_offset, BitVec.add_assoc]
    rfl
  constructor
  · rw [frame_offset, BitVec.add_assoc]
    rfl
  · symm
    exact BitVec.sub_add_cancel _ _

theorem midSaved {base : Val} {s mid : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    mid.mem.readSize .q (frame s + 32) = s.regs.rdi ∧
      mid.mem.readSize .q (frame s + 40) = s.regs.rdx ∧
      mid.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  obtain ⟨at32, at40, atRet⟩ := spillLocations s
  have stable (off : Nat) (h : 64 ≤ off) (bound : off + 8 ≤ 136)
      (apart : off + 8 ≤ 120 ∨ 128 ≤ off) :
      mid.mem.readSize .q (wholeFrame s + BitVec.ofNat 64 off) =
        (staged base s 5).mem.readSize .q (wholeFrame s + BitVec.ofNat 64 off) := by
    apply readAgree (nestedMemory e called (protectedUpper _ _ h (by omega)) ?_)
    rw [resultAddress]
    exact apartOffsets _ off 120 (by omega) (by decide) apart
  have cleanPush (off : Nat) (bound : 72 ≤ off) (fits : off + 8 ≤ 136) :
      Disjoint (wholeFrame s + BitVec.ofNat 64 off) 8 (pushed s) 8 := by
    rw [push_offset]
    exact apartOffsets _ off 64 (by omega) (by decide) (.inr bound)
  constructor
  · calc
      _ = (staged base s 5).mem.readSize .q (frame s + 32) := by rw [at32]; exact stable 104 (by decide) (by decide) (by decide)
      _ = (spills s).readSize .q (frame s + 32) := readWord_disjoint _ _ _ _ (at32.symm ▸ cleanPush 104 (by decide) (by decide))
      _ = _ := by
        unfold spills
        rw [readWord_disjoint _ _ _ _ (by rw [at32, at40]; exact apartOffsets _ 104 112 (by decide) (by decide) (by decide))]
        exact readSize_writeSize_q _ _ _
  constructor
  · calc
      _ = (staged base s 5).mem.readSize .q (frame s + 40) := by rw [at40]; exact stable 112 (by decide) (by decide) (by decide)
      _ = (spills s).readSize .q (frame s + 40) := readWord_disjoint _ _ _ _ (at40.symm ▸ cleanPush 112 (by decide) (by decide))
      _ = _ := readSize_writeSize_q _ _ _
  · calc
      _ = (staged base s 5).mem.readSize .q s.regs.rsp := by rw [atRet]; exact stable 128 (by decide) (by decide) (by decide)
      _ = (spills s).readSize .q s.regs.rsp := readWord_disjoint _ _ _ _ (atRet.symm ▸ cleanPush 128 (by decide) (by decide))
      _ = _ := by
        unfold spills
        rw [readWord_disjoint _ _ _ _ (by rw [atRet, at40]; exact apartOffsets _ 128 112 (by decide) (by decide) (by decide)),
          readWord_disjoint _ _ _ _ (by rw [atRet, at32]; exact apartOffsets _ 128 104 (by decide) (by decide) (by decide))]

end Libp2p.AppStream.X86_64
