import Proofs.QResetX86_64Call

namespace Libp2p.QReset.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
variable [placement : Placement]

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def quota (q : Input) : Nat := (reservation q).offset
def handleAddress (s : Cpu) (q : Input) : Val := queue s (quota q + 16)

theorem allocated_full {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) (fits : q.fits) :
    allocated base s q =
      let m := spent base s q 5
      let b := reservation q
      let count := m.writeSize .q (queue s 16) (BitVec.ofNat 64 b.newCount)
      let last := count.writeSize .q (queue s b.last) 0
      let sized := last.writeSize .q (queue s b.offset) (BitVec.ofNat 64 size)
      let tagged := sized.writeSize .q (queue s (b.offset + 8)) kind
      tagged.writeSize .q (slot s 56) (BitVec.ofNat 64 b.offset) := by
  have good := (reservation_fits q e.layout).mpr fits
  simp only [allocated, QEvent.X86_64.referenceMemory, QEvent.reference, good, if_true,
    QEvent.X86_64.applyChange, QEvent.X86_64.stateAddr, QEvent.X86_64.outputAddr]
  rfl

theorem allocated_empty {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) (fits : ¬ q.fits) :
    allocated base s q = spent base s q 5 := by
  have no : ¬ (reservation q).enough := fun h => fits ((reservation_fits q e.layout).mp h)
  simp only [allocated, QEvent.X86_64.referenceMemory, QEvent.reference, no, if_false]
  rfl

omit placement in
theorem word_in_queue {s : Cpu} {q : Input} {n : Nat} (bound : n + 8 ≤ q.header.size.toNat) :
    ∀ a, Span (queue s n) 8 a → Span s.regs.rdi q.header.size.toNat a :=
  fun _ => subspan bound

theorem reserve_agree {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) {a : Val} {n : Nat}
    (state : Disjoint a n s.regs.rdi q.header.size.toNat) (output : Disjoint a n (slot s 56) 8) :
    Agree (allocated base s q) (spent base s q 5) a n := by
  by_cases h : q.fits
  · rw [allocated_full e h]
    have header := e.layout.2.1
    change 24 + q.header.count.toNat ≤ q.header.size.toNat at header
    have full : (reservation q).offset + 32 ≤ q.header.size.toNat := h
    simp only [reservation_last]
    have away (i : Nat) (bound : i + 8 ≤ q.header.size.toNat) :
        Disjoint a n (queue s i) 8 := fun p safe heap => state p safe (word_in_queue bound p heap)
    have first : Agree (spent base s q 5) (spent base s q 5) a n := fun _ _ => rfl
    exact ((((first.writeWord (away 16 (by omega))).writeWord (away _ (by omega))).writeWord
      (away _ (by omega))).writeWord (away _ (by omega))).writeWord output
  · rw [allocated_empty e h]
    exact fun _ _ => rfl

theorem allocated_loaded {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    HasImage base (allocated base s q) := by
  have old := spent_agree base s q 5 e.wrapperStack
  have recent := reserve_agree e (fun a code data => e.stateWrapper a data code)
    (fun a code data => e.wrapperStack a code
      (subspan (offset := 56) (by decide : 56 + 8 ≤ 88) data))
  exact wrapper_agree (fun a h => (recent a h).trans (old a h)) e.wrapper

theorem allocated_read {base : Val} {s : Cpu} {q : Input} (e : Entry base s q)
    (i : Nat) (bound : i + 8 ≤ 88) (away : i + 8 ≤ 56 ∨ 56 + 8 ≤ i) :
    (allocated base s q).readSize .q (slot s i) = (spent base s q 5).readSize .q (slot s i) :=
  (reserve_agree e
    (fun a stack data => e.stateStack a data (subspan (offset := i) bound stack))
    (slots_apart s bound (by decide) away)).readWord

theorem allocated_offset {base : Val} {s : Cpu} {q : Input} (e : Entry base s q)
    (fits : q.fits) :
    (allocated base s q).readSize .q (slot s 56) = BitVec.ofNat 64 (quota q) := by
  rw [allocated_full e fits]
  exact readSize_writeSize_q _ _ _

theorem allocated_return {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    (allocated base s q).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  rw [← slot80 s, allocated_read e 80 (by decide) (.inr (by decide))]
  exact spills_read_other base s q s.mem 10 [8, 9, 5, 6, 0] (by decide +kernel)

def completeMemory (base : Val) (s : Cpu) (q : Input) : Mem :=
  if q.fits then (allocated base s q).writeSize .q (handleAddress s q) q.stream
  else allocated base s q

theorem complete_memory {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    completeMemory base s q = finalMemory base s q := by
  by_cases fits : q.fits
  · simp only [completeMemory, fits, if_true, allocated_full e fits, handleAddress,
      finalMemory, reference, reservation_last, spent_full]
    rfl
  · simp only [completeMemory, fits, if_false, allocated_empty e fits, finalMemory, reference,
      spent_full]

theorem complete_return {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    (completeMemory base s q).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  by_cases fits : q.fits
  · simp only [completeMemory, fits, if_true]
    rw [MplexHeader.X86_64.Memory.readWord_disjoint]
    · exact allocated_return e
    · intro a returnWord handleWord
      apply e.stateStack a
        (word_in_queue (stream_fits q fits) a handleWord)
      rw [← slot80 s] at returnWord
      exact subspan (offset := 80) (by decide : 80 + 8 ≤ 88) returnWord
  · simp only [completeMemory, fits, if_false]
    exact allocated_return e

theorem complete_loaded {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    HasImage base (completeMemory base s q) := by
  by_cases fits : q.fits
  · simp only [completeMemory, fits, if_true]
    apply wrapper_agree _ (allocated_loaded e)
    apply Agree.writeWord (fun _ _ => rfl)
    intro a code handleWord
    exact e.stateWrapper a (word_in_queue (stream_fits q fits) a handleWord) code
  · simpa [completeMemory, fits] using allocated_loaded e

end Libp2p.QReset.X86_64
