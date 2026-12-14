import Proofs.QCloseX86_64Call

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxRecDepth 6000

def reservedMemory (s : Cpu) (q : Input) : Mem :=
  QEvent.X86_64.referenceMemory (afterSetup s) (reservation q)

def queueWrites (s : Cpu) (q : Input) (m : Mem) : Mem :=
  let counted := m.writeSize .q (queueWord s 16) (BitVec.ofNat 64 (reservation q).newCount)
  let coded := counted.writeSize .q (queueWord s ((reservation q).offset + 24)) 0
  let sized := coded.writeSize .q (queueWord s (reservation q).offset) (BitVec.ofNat 64 size)
  sized.writeSize .q (queueWord s ((reservation q).offset + 8)) kind

theorem reserved_denied {base : Val} {s : Cpu} {q : Input} (e : Entry base s q)
    (denied : ¬ q.fits) : reservedMemory s q = stackWrites base s q s.mem := by
  obtain ⟨_, _, _, _, _, _, _, mem⟩ := setup_effect e
  simp [reservedMemory, QEvent.X86_64.referenceMemory, QEvent.reference,
    reservation_fits q e.queueLayout, denied, mem]

theorem reserved_ok {base : Val} {s : Cpu} {q : Input} (e : Entry base s q)
    (yes : q.fits) : reservedMemory s q =
      (queueWrites s q (stackWrites base s q s.mem)).writeSize .q (slot s 3)
        (BitVec.ofNat 64 (reservation q).offset) := by
  obtain ⟨_, _, _, rdi, _, rdx, _, mem⟩ := setup_effect e
  simp only [reservedMemory, QEvent.X86_64.referenceMemory, QEvent.reference,
    if_pos ((reservation_fits q e.queueLayout).mpr yes), QEvent.X86_64.applyChange,
    QEvent.X86_64.stateAddr, QEvent.X86_64.outputAddr, reservation_last, queueWrites, rdi, rdx, mem]
  rfl

theorem queue_frame {s : Cpu} {q : Input} {a : Val} {n : Nat}
    (layout : QRoom.EventListCapacity q.header) (yes : q.fits)
    (apart : Disjoint a n s.regs.rdi q.header.size.toNat) (m : Mem) :
    Agree (queueWrites s q m) m a n := by
  have fit : (reservation q).offset + 32 ≤ q.header.size.toNat := yes
  have least : QRoom.headerBytes ≤ q.header.size.toNat := by have := layout.2.1; omega
  have h : 24 ≤ QRoom.headerBytes := by decide
  have safe (off : Nat) (ok : off + 8 ≤ q.header.size.toNat) :
      Disjoint a n (queueWord s off) 8 :=
    fun p hp hw => apart p hp (subspan ok hw)
  exact ((((show Agree m m a n from fun _ _ => rfl).writeWord
    (safe 16 (by omega))).writeWord
    (safe ((reservation q).offset + 24) (by omega))).writeWord
    (safe (reservation q).offset (by omega))).writeWord
    (safe ((reservation q).offset + 8) (by omega))

theorem code_after {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    HasImage base (reservedMemory s q) := by
  have saved := each_spill (base := base) (q := q) e.wrapperFrame
  apply image_agree _ e.wrapper
  by_cases yes : q.fits
  · rw [reserved_ok e yes]
    have queue := queue_frame e.queueLayout yes
      (fun a left right => e.stateWrapper a right left) (stackWrites base s q s.mem)
    exact (show Agree _ _ base image.length from fun a h => (queue a h).trans (saved a h)).writeWord
      (fun a left right => e.wrapperFrame a left (slot_frame s 3 (by decide) right))
  · rw [reserved_denied e yes]; exact saved

theorem slot_after {base : Val} {s : Cpu} {q : Input} (e : Entry base s q)
    (i : Nat) (fit : 8*i+8 ≤ 56) (out : 8*i+8 ≤ 24 ∨ 32 ≤ 8*i) :
    Agree (reservedMemory s q) (stackWrites base s q s.mem) (slot s i) 8 := by
  by_cases yes : q.fits
  · rw [reserved_ok e yes]
    exact (queue_frame e.queueLayout yes
      (fun a h k => e.stateFrame a k (slot_frame s i fit h)) _).writeWord
      (slots_apart s i 3 8 8 fit (by decide) out)
  · rw [reserved_denied e yes]; exact fun _ _ => rfl

theorem resumeSlot (s : Cpu) : privateStack s = slot s 0 := by simp [slot]

theorem handle_after {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    (reservedMemory s q).readSize .q (slot s 5) = q.connection := by
  refine (slot_after e 5 (by decide) (by decide)).readWord.trans ?_
  have zero := slots_apart s 5 0 8 8 (by decide) (by decide) (by decide)
  rw [← resumeSlot s] at zero
  exact (readWord_disjoint _ _ _ _ zero).trans
    ((readWord_disjoint _ _ _ _ (slots_apart s 5 2 8 8 (by decide) (by decide) (by decide))).trans
      ((readWord_disjoint _ _ _ _ (slots_apart s 5 1 8 8 (by decide) (by decide) (by decide))).trans
        (VarintLength.X86_64.read_write_word _ _ _)))

theorem queue_after {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    (reservedMemory s q).readSize .q (slot s 4) = s.regs.rdi := by
  refine (slot_after e 4 (by decide) (by decide)).readWord.trans ?_
  have zero := slots_apart s 4 0 8 8 (by decide) (by decide) (by decide)
  rw [← resumeSlot s] at zero
  exact (readWord_disjoint _ _ _ _ zero).trans
    ((readWord_disjoint _ _ _ _ (slots_apart s 4 2 8 8 (by decide) (by decide) (by decide))).trans
      ((readWord_disjoint _ _ _ _ (slots_apart s 4 1 8 8 (by decide) (by decide) (by decide))).trans
        ((readWord_disjoint _ _ _ _ (slots_apart s 4 5 8 8 (by decide) (by decide) (by decide))).trans
          (VarintLength.X86_64.read_write_word _ _ _))))

theorem allocated_after {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) (yes : q.fits) :
    (reservedMemory s q).readSize .q (slot s 3) = BitVec.ofNat 64 (reservation q).offset :=
  (congrArg (fun m : Mem => m.readSize .q (slot s 3)) (reserved_ok e yes)).trans
    (VarintLength.X86_64.read_write_word _ _ _)

theorem original_rsp (s : Cpu) : slot s 6 = s.regs.rsp := by
  change s.regs.rsp - 48#64 + 48#64 = s.regs.rsp
  exact BitVec.sub_add_cancel _ _

theorem old_return {base : Val} {s : Cpu} {q : Input} (e : Entry base s q) :
    (reservedMemory s q).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  have h := (slot_after e 6 (by decide) (by decide)).readWord
  rw [original_rsp] at h
  refine h.trans ?_
  have sep (i : Nat) (ok : 8*i+8 ≤ 48) : Disjoint s.regs.rsp 8 (slot s i) 8 :=
    original_rsp s ▸ slots_apart s 6 i 8 8 (by decide) (by omega) (.inr ok)
  have zero : Disjoint s.regs.rsp 8 (privateStack s) 8 := by
    rw [resumeSlot]; exact sep 0 (by decide)
  exact (readWord_disjoint _ _ _ _ zero).trans
    ((readWord_disjoint _ _ _ _ (sep 2 (by decide))).trans
      ((readWord_disjoint _ _ _ _ (sep 1 (by decide))).trans
        ((readWord_disjoint _ _ _ _ (sep 5 (by decide))).trans
          (readWord_disjoint _ _ _ _ (sep 4 (by decide))))))

end Libp2p.QClose.X86_64
