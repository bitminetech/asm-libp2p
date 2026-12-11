import Proofs.StreamHandleX86_64Steps
import Proofs.StreamHandleReference

namespace Libp2p.StreamHandle.X86_64

open X86
open MplexHeader (Disjoint Span subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

variable [placement : Placement]

omit placement in
theorem slot_in_frame (s : Cpu) (i : StackWord) :
    ∀ a, Span (slot s i) 8 a → Span (privateStack s) 72 a := by
  have bound : ∀ i : StackWord, offset i + 8 ≤ 72 := by decide +kernel
  exact fun _ => subspan (offset := offset i) (bound i)

omit placement in
theorem slots_apart (s : Cpu) (i j : StackWord) (different : i ≠ j) :
    Disjoint (slot s i) 8 (slot s j) 8 := by
  rintro a ⟨x,hx,ax⟩ ⟨y,hy,ay⟩
  have same : privateStack s + BitVec.ofNat 64 (offset i + x) =
      privateStack s + BitVec.ofNat 64 (offset j + y) := by
    simpa only [slot, BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have natural := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp same)
  have limits : ∀ i : StackWord, offset i ≤ 64 := by decide +kernel
  have lx : offset i + x < 2^64 := by have := limits i; omega
  have ly : offset j + y < 2^64 := by have := limits j; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly] at natural
  have separated : ∀ i j : StackWord, i ≠ j → offset i + 8 ≤ offset j ∨ offset j + 8 ≤ offset i :=
    by decide +kernel
  have bounds := separated i j different
  omega

omit placement in
theorem spills_agree (base : Val) (s : Cpu) (m : Mem) (is : List StackWord)
    {p : Val} {n : Nat} (apart : Disjoint p n (privateStack s) 72) :
    Agree (is.foldl (spillSlot base s) m) m p n := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons i is ih =>
    have first : Agree (spillSlot base s m i) m p n :=
      Agree.writeWord (fun _ _ => rfl) (fun a data atSlot => apart a data (slot_in_frame s i a atSlot))
    exact fun a span => (ih _ a span).trans (first a span)

omit placement in
theorem spent_agree (base : Val) (s : Cpu) {p : Val} {n : Nat}
    (apart : Disjoint p n (privateStack s) 72) : Agree (spent base s) s.mem p n :=
  spills_agree base s s.mem _ apart

omit placement in
private theorem read_spill (base : Val) (s : Cpu) (m : Mem) (i : StackWord) :
    (spillSlot base s m i).readSize .q (slot s i) = saved base s i :=
  readSize_writeSize_q _ _ _

omit placement in
private theorem spills_other (base : Val) (s : Cpu) (m : Mem) (i : StackWord)
    (is : List StackWord) (notWritten : i ∉ is) :
    Agree (is.foldl (spillSlot base s) m) m (slot s i) 8 := by
  induction is generalizing m with
  | nil => exact fun _ _ => rfl
  | cons j is ih =>
    have disjoint := slots_apart s i j (fun equal => notWritten (by simp [equal]))
    have writes : Agree (spillSlot base s m j) m (slot s i) 8 :=
      Agree.writeWord (fun _ _ => rfl) disjoint
    exact fun a span => (ih _ (fun h => notWritten (by simp [h])) a span).trans (writes a span)

omit placement in
theorem slot4 (s : Cpu) : slot s 4 = s.regs.rsp := by
  change s.regs.rsp - 64#64 + 64#64 = s.regs.rsp
  rw [BitVec.sub_add_cancel]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 12000 in
omit placement in
theorem spent_read (base : Val) (s : Cpu) (i : StackWord) :
    (spent base s).readSize .q (slot s i) = saved base s i := by
  have values : ∀ i : StackWord, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide +kernel
  rcases values i with rfl | rfl | rfl | rfl | rfl <;>
    simp only [spent, List.foldl_cons, List.foldl_nil]
  · exact (spills_other base s (spillSlot base s s.mem 0) 0 [1,2,3] (by decide)).readWord.trans
      (read_spill base s s.mem 0)
  · let before := spillSlot base s s.mem 0
    exact (spills_other base s (spillSlot base s before 1) 1 [2,3] (by decide)).readWord.trans
      (read_spill base s before 1)
  · let before := spillSlot base s (spillSlot base s s.mem 0) 1
    exact (spills_other base s (spillSlot base s before 2) 2 [3] (by decide)).readWord.trans
      (read_spill base s before 2)
  · exact read_spill base s (spillSlot base s (spillSlot base s (spillSlot base s s.mem 0) 1) 2) 3
  · have same := (spills_other base s s.mem 4 [0,1,2,3] (by decide)).readWord
    simp only [List.foldl_cons, List.foldl_nil] at same
    rw [same, slot4]
    rfl

omit placement in
theorem slot0 (s : Cpu) : slot s 0 = descriptor s := by
  exact (frame_offset s 32).symm

omit placement in
theorem slot1 (s : Cpu) : slot s 1 = descriptor s + 8#64 := by
  change privateStack s + 48#64 = descriptor s + 8#64
  rw [← slot0 s]
  change _ = privateStack s + 40#64 + 8#64
  rw [BitVec.add_assoc]
  rfl

omit placement in
theorem slot2 (s : Cpu) : slot s 2 = descriptor s + 16#64 := by
  change privateStack s + 56#64 = descriptor s + 16#64
  rw [← slot0 s]
  change _ = privateStack s + 40#64 + 16#64
  rw [BitVec.add_assoc]
  rfl

omit placement in
theorem slot3 (s : Cpu) : slot s 3 = privateStack s := by
  change privateStack s + 0#64 = _
  rw [BitVec.add_zero]

theorem checked_setup {base : Val} {s : Cpu} {pick : Selection extent} (entry : Entry base s extent pick) :
    let t := afterSetup s
    Retires base (setupTrace base s) s t ∧ t.rip = leaf base ∧ t.ms = none ∧
      t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = descriptor s ∧ t.regs.rdx = s.regs.rdx ∧
      t.regs.rsp = privateStack s ∧ t.mem = spent base s := by
  have tableApart : Disjoint (s.regs.rdi + 1312#64) 8 (descriptor s) 8 := by
    intro a table descriptorByte
    have fit := pick.valid.fits
    have fixed := pick.valid.fixed
    exact entry.stateFrame a (subspan (offset := 1312) (by omega) table)
      (slot_in_frame s 0 a (slot0 s ▸ descriptorByte))
  have tableRead := readWord_disjoint s.mem _ _ (s.mem.readSize .q s.regs.rsi) tableApart
  obtain ⟨steps, pc, running, state, input, output, stack, mem⟩ :=
    setup_effect entry.entryPC entry.running entry.wrapper entry.wrapperFrame entry.calleePC tableRead
  have memory : (afterSetup s).mem = spent base s := by
    rw [mem]
    unfold spent
    simp only [List.foldl_cons, List.foldl_nil, spillSlot, slot0, slot1, slot2, slot3]
    rfl
  exact ⟨steps, pc, running, state, input, output, stack, memory⟩

end Libp2p.StreamHandle.X86_64
