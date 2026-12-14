import Proofs.OutDropX86_64Reserve

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

open MplexHeader (subspan)

def Completed (base : Val) (s : Cpu) (m : Mem) : Prop :=
  Copy.X86_64.Shadow m
    (Copy.runJob (Copy.X86_64.byteView (savedFrame base s)) (job (length s) (count s))
      (slot s 7).toNat (state s + 8#64).toNat).2

def publish (s : Cpu) (m : Mem) : Mem :=
  m.writeSize .q (state s) (BitVec.ofNat 64 (length s - count s))

theorem stackReturn (s : Cpu) : slot s 10 = s.regs.rsp := by
  change s.regs.rsp - 80#64 + 80#64 = _
  rw [BitVec.sub_add_cancel]

theorem savedOutside (base : Val) (s : Cpu) (a : Val) (away : ¬ Span (frame s) 80 a) :
    (savedFrame base s).read a = s.mem.read a := by
  have noSlot (i : Fin 10) (j : Nat) (hj : j < 8) (eq : a = slot s i.val + BitVec.ofNat 64 j) :
      False := away (subspan (offset := 8 * i.val) (size := 8)
        (by have := i.isLt; omega) ⟨j, hj, eq⟩)
  have same (xs : List (Fin 10)) (m : Mem) :
      (xs.foldl (writeSlot s) m).read a = m.read a := by
    induction xs generalizing m with
    | nil => rfl
    | cons i rest ih =>
      rw [List.foldl_cons, ih]
      exact VarintPut.X86_64.writeN_frame m (slot s i.val) a (savedWord s i) 8 (noSlot i)
  change ((savedWords.foldl (writeSlot s) s.mem).writeSize .q (frame s) (resume base)).read a = _
  refine Eq.trans (VarintPut.X86_64.writeN_frame (savedWords.foldl (writeSlot s) s.mem)
    (frame s) a (resume base) 8 ?_) (same savedWords s.mem)
  exact fun j hj eq => away ⟨j, by omega, eq⟩

theorem completedOutside {base : Val} {s : Cpu} {m : Mem}
    (valid : accepts (length s) (count s)) (done : Completed base s m)
    (a : Val) (away : ¬ Span (state s + 8#64) (length s - count s) a) :
    m.read a = (savedFrame base s).read a := by
  have outside : ¬ Copy.Within (state s + 8#64).toNat (length s - count s) a.toNat := by
    intro h
    have eq : (state s + 8#64).toNat + (a.toNat - (state s + 8#64).toNat) = a.toNat :=
      Nat.add_sub_of_le h.1
    apply away
    refine ⟨a.toNat - (state s + 8#64).toNat, by unfold Copy.Within at h; omega, ?_⟩
    simpa only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      (congrArg (BitVec.ofNat 64) eq).symm
  have b := done a.toNat a.isLt
  rw [Copy.runJob, copy_plan valid] at b
  simp only [Copy.reference, if_neg outside, Copy.X86_64.byteView,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at b
  exact congrArg UInt8.toBitVec b

theorem restState {s : Cpu} (valid : accepts (length s) (count s))
    {a : Val} (h : Span (state s + 8#64) (length s - count s) a) :
    Span (state s) (8+capacity) a :=
  subspan (offset := 8) (by have := valid.2; omega) h

theorem completedStack {base : Val} {s : Cpu} {m : Mem} (e : Entry base s)
    (valid : accepts (length s) (count s)) (done : Completed base s m) :
    Agree m (savedFrame base s) (frame s) 88 := by
  intro a member
  exact completedOutside valid done a (fun h => e.stateFrame a (restState valid h) member)

theorem outsideState {s : Cpu} {a : Val} (outside : ¬ Span (state s) (8 + capacity) a) :
    ¬ Span (state s) 8 a := by
  rintro ⟨i, hi, eq⟩
  exact outside ⟨i, by omega, eq⟩

theorem publishedOutside {base : Val} {s : Cpu} {m : Mem}
    (valid : accepts (length s) (count s)) (done : Completed base s m)
    (a : Val) (away : ¬ Writable s a) : (publish s m).read a = s.mem.read a := by
  refine Eq.trans (VarintPut.X86_64.writeN_frame m (state s) a
    (BitVec.ofNat 64 (length s - count s)) 8 ?_) ?_
  · exact fun j hj eq => away (.inr ⟨valid, .inl ⟨j, hj, eq⟩⟩)
  · exact (completedOutside valid done a (fun h => away (.inr ⟨valid, .inr h⟩))).trans
      (savedOutside base s a (fun h => away (.inl h)))

theorem completedCode {base : Val} {s : Cpu} {m : Mem} (e : Entry base s)
    (valid : accepts (length s) (count s)) (done : Completed base s m) :
    HasImage base m ∧ HasImage base (publish s m) := by
  have agree : Agree m s.mem base image.length := by
    intro a member
    exact (completedOutside valid done a (fun h => e.stateWrapper a (restState valid h) member)).trans
      (savedAgree s e.wrapperFrame a member)
  exact ⟨imageAgree agree e.wrapperImage,
    imageAgree (agree.writeWord (fun a member => outsideState fun h =>
      e.stateWrapper a h member)) e.wrapperImage⟩

end Libp2p.OutDrop.X86_64
