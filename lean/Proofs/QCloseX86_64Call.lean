import Proofs.QCloseX86_64Setup
import Proofs.QEventX86_64Equal

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

theorem each_spill {base : Addr} {s : Cpu} {q : Input} {p : Addr} {n : Nat}
    (apart : Disjoint p n (privateStack s) 56) :
    Agree (stackWrites base s q s.mem) s.mem p n := by
  have slice (i : Nat) (fit : 8 * i + 8 ≤ 56) : Disjoint p n (slot s i) 8 :=
    fun a h k => apart a h (slot_frame s i fit k)
  exact (((((show Agree s.mem s.mem p n from fun _ _ => rfl).writeWord
    (slice 4 (by decide))).writeWord (slice 5 (by decide))).writeWord
    (slice 1 (by decide))).writeWord (slice 2 (by decide))).writeWord
    (fun a hp hs => apart a hp (let ⟨j, h, x⟩ := hs; ⟨j, by omega, x⟩))

theorem slots_apart (s : Cpu) (i j ni nj : Nat) (left : 8*i + ni ≤ 56)
    (right : 8*j + nj ≤ 56) (range : 8*i + ni ≤ 8*j ∨ 8*j + nj ≤ 8*i) :
    Disjoint (slot s i) ni (slot s j) nj := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have addresses : privateStack s + BitVec.ofNat 64 (8*i+x) =
      privateStack s + BitVec.ofNat 64 (8*j+y) := by
    simpa only [slot, BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have eq := congrArg BitVec.toNat ((BitVec.add_right_inj (privateStack s)).mp addresses)
  have lx : 8*i+x < 2^64 := by omega
  have ly : 8*j+y < 2^64 := by omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lx, Nat.mod_eq_of_lt ly] at eq
  omega

theorem slot_add (s : Cpu) (i j : Nat) :
    slot s i + BitVec.ofNat 64 j = privateStack s + BitVec.ofNat 64 (8*i+j) := by
  simp [slot, BitVec.ofNat_add, BitVec.add_assoc]

theorem leafImage_agree {base : Val} {m n : Mem}
    (agreement : Agree m n base QEvent.X86_64.image.length)
    (loaded : QEvent.X86_64.ImageLoaded base n) : QEvent.X86_64.ImageLoaded base m := by
  unfold QEvent.X86_64.ImageLoaded QEvent.X86_64.memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i inside
  rw [agreement _ ⟨i, List.mem_range.mp inside, rfl⟩]

theorem slot_nat {base : Addr} {s : Cpu} {q : Input} (e : Entry base s q)
    (i : Nat) (h : 8 * i ≤ 48) :
    (slot s i).toNat = s.regs.rsp.toNat - 48 + 8 * i := by
  have b : (privateStack s).toNat = s.regs.rsp.toNat - 48 :=
    BitVec.toNat_sub_of_le e.frameExtent.1
  rw [slot, BitVec.toNat_add, b, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8*i < 2^64)]
  have := e.frameExtent.2
  exact Nat.mod_eq_of_lt (by omega)

theorem savedKind (base : Addr) (s : Cpu) (q : Input) :
    (stackWrites base s q s.mem).readSize .q (slot s 1) = kind := by
  have same : privateStack s = slot s 0 := by simp [slot]
  have boundary := slots_apart s 1 0 8 8 (by decide) (by decide) (by decide)
  rw [← same] at boundary
  exact (readWord_disjoint _ _ _ _ boundary).trans
    ((readWord_disjoint _ _ _ _ (slots_apart s 1 2 8 8 (by decide) (by decide) (by decide))).trans
      (VarintLength.X86_64.read_write_word _ _ _))

theorem savedSize (base : Addr) (s : Cpu) (q : Input) :
    (stackWrites base s q s.mem).readSize .q (slot s 2) = BitVec.ofNat 64 size := by
  have same : privateStack s = slot s 0 := by simp [slot]
  have boundary := slots_apart s 2 0 8 8 (by decide) (by decide) (by decide)
  rw [← same] at boundary
  exact (readWord_disjoint _ _ _ _ boundary).trans
    (VarintLength.X86_64.read_write_word _ _ _)

theorem savedResume (base : Addr) (s : Cpu) (q : Input) :
    (stackWrites base s q s.mem).readSize .q (privateStack s) = resume base :=
  VarintLength.X86_64.read_write_word _ _ _

theorem point (s : Cpu) {i n : Nat} (fit : 8*i+n ≤ 56) :
    ∀ k : Fin n, Span (privateStack s) 56 (slot s i + BitVec.ofNat 64 k.val) := by
  intro k
  rw [slot_add]
  exact ⟨8*i+k.val, by have := k.isLt; omega, rfl⟩

theorem leaf_entry {base : Addr} {s : Cpu} {q : Input} (e : Entry base s q) :
    QEvent.X86_64.Entry (callee base) (afterSetup s) (reservation q) := by
  obtain ⟨_, pc, run, rdi, rsi, rdx, rsp, mem⟩ := setup_effect e
  have slots0 : privateStack s = slot s 0 := by simp [slot]
  have slots2 : slot s 1 + 8#64 = slot s 2 := by
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, slot_add]; rfl
  have frameNat := e.frameExtent
  have stackNat : (privateStack s).toNat = s.regs.rsp.toNat - 48 :=
    BitVec.toNat_sub_of_le e.frameExtent.1
  have stackRW : (afterSetup s).mem.readSize .q (afterSetup s).regs.rsp = resume base := by
    rw [mem, rsp, savedResume]
  have stateSize : 24 ≤ q.header.size.toNat := by
    have layout := e.queueLayout
    exact Nat.le_trans (by decide : 24 ≤ QRoom.headerBytes) (by have l := layout.2.1; omega)
  have readQ (i : Nat) (h : i + 8 ≤ q.header.size.toNat) :
      (stackWrites base s q s.mem).readSize .q (queueWord s i) = s.mem.readSize .q (queueWord s i) :=
    (show Agree (stackWrites base s q s.mem) s.mem (queueWord s i) 8 from
      fun a hmem => each_spill e.stateFrame a (subspan h hmem)).readWord
  refine {
    layout := reservation_layout q e.queueLayout, loaded := ?_, running := run, pc := pc,
    stateSpan := ?_, inputSpan := ?_, outputSpan := ?_, stateAligned := ?_, inputAligned := ?_,
    outputAligned := ?_, stackAligned := ?_, stackCanonical := ?_, returnCanonical := ?_,
    fullCanonical := e.calleeFullCanonical, returnOutside := ?_, stateCode := ?_, stateInput := ?_,
    stateStack := ?_, outputState := ?_, outputInput := ?_, outputStack := ?_, outputCode := ?_,
    stateCanonical := ?_, inputCanonical := ?_, outputCanonical := ?_, kindWord := ?_,
    requestWord := ?_, sizeWord := ?_, countWord := ?_ }
  · rw [mem]; exact leafImage_agree (each_spill e.leafFrame) e.leafImage
  · simpa [rdi, reservation] using e.stateExtent
  · unfold QEvent.X86_64.inputAddr; rw [rsi, slot_nat e 1 (by decide)]; omega
  · unfold QEvent.X86_64.outputAddr; rw [rdx, slot_nat e 3 (by decide)]; omega
  · simpa [rdi] using e.stateAligned
  · unfold QEvent.X86_64.inputAddr
    rw [rsi, slot_nat e 1 (by decide)]; have := e.stackAligned; omega
  · unfold QEvent.X86_64.outputAddr
    rw [rdx, slot_nat e 3 (by decide)]; have := e.stackAligned; omega
  · rw [rsp, stackNat]; have := e.stackAligned; omega
  · intro i
    rw [rsp]
    exact e.frameCanonical ⟨i.val, by have := i.isLt; omega⟩
  · rw [stackRW]; exact e.resumeCanonical
  · intro off member
    rw [stackRW]
    intro eq
    have fits : ∀ x ∈ QEvent.X86_64.offsets, x < QEvent.X86_64.image.length := by decide +kernel
    have overlap : Span (callee base) QEvent.X86_64.image.length (resume base) :=
      ⟨off, fits _ member, eq⟩
    have nonoverlap : ¬Span (callee base) QEvent.X86_64.image.length (resume base) := by
      rintro ⟨i, hi, eqPC⟩
      have offEq : (127#64) = BitVec.ofNat 64 i := by
        have h : base - 80#64 + 127#64 = base + 47#64 := by
          rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
        change base + 47#64 = (base - 80#64) + BitVec.ofNat 64 i at eqPC
        rw [← h] at eqPC
        exact (BitVec.add_right_inj _).mp eqPC
      have := congrArg BitVec.toNat offEq
      have hni : i < 80 := Nat.lt_of_lt_of_le hi (by decide +kernel)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)] at this
      omega
    exact nonoverlap overlap
  · rw [rdi]; intro i j eq
    exact e.stateLeaf _ ⟨i, i.isLt, rfl⟩ ⟨j, j.isLt, eq⟩
  · unfold QEvent.X86_64.inputAddr
    rw [rdi, rsi]
    intro i j eq
    exact e.stateFrame _ ⟨i, i.isLt, rfl⟩ (eq ▸ point s (i := 1) (by decide) j)
  · rw [rdi, rsp, slots0]
    intro i j eq
    exact e.stateFrame _ ⟨i, i.isLt, rfl⟩ (eq ▸ point s (i := 0) (by decide) j)
  · unfold QEvent.X86_64.outputAddr
    rw [rdi, rdx]
    intro i j eq
    exact e.stateFrame _ ⟨j, j.isLt, eq⟩ (point s (i := 3) (by decide) i)
  · unfold QEvent.X86_64.outputAddr QEvent.X86_64.inputAddr
    rw [rdx, rsi]
    intro i j eq
    exact slots_apart s 3 1 8 16 (by decide) (by decide) (by decide) _ ⟨i, i.isLt, rfl⟩ ⟨j, j.isLt, eq⟩
  · unfold QEvent.X86_64.outputAddr
    rw [rdx, rsp, slots0]
    intro i j eq
    exact slots_apart s 3 0 8 8 (by decide) (by decide) (by decide) _ ⟨i, i.isLt, rfl⟩ ⟨j, j.isLt, eq⟩
  · unfold QEvent.X86_64.outputAddr
    rw [rdx]
    intro i j eq
    exact e.leafFrame _ ⟨j, j.isLt, eq⟩ (point s (i := 3) (by decide) i)
  · unfold QEvent.X86_64.stateAddr
    rw [rdi]; exact e.stateCanonical
  · unfold QEvent.X86_64.inputAddr
    intro i
    rw [rsi, slot_add]; exact e.frameCanonical ⟨8+i.val, by have := i.isLt; omega⟩
  · unfold QEvent.X86_64.outputAddr
    intro i
    rw [rdx, slot_add]; exact e.frameCanonical ⟨24+i.val, by have := i.isLt; omega⟩
  · unfold QEvent.X86_64.inputAddr; rw [rsi, mem, savedKind]; rfl
  · unfold QEvent.X86_64.inputAddr
    rw [rsi, show (8 : Val) = 8#64 from rfl, slots2, mem, savedSize]; rfl
  · unfold QEvent.X86_64.stateAddr
    rw [rdi, mem]
    exact (readQ 0 (by omega)).trans e.sizeWord
  · unfold QEvent.X86_64.stateAddr
    rw [rdi, mem]
    exact (readQ 16 (by omega)).trans e.countWord

theorem leaf_trace {base : Addr} {s : Cpu} {q : Input} (e : Entry base s q) :
    QEvent.X86_64.callTrace (callee base) (afterSetup s) (reservation q) = leafTrace base s q := by
  obtain ⟨_, _, _, rdi, rsi, rdx, rsp, _⟩ := setup_effect e
  have sum : slot s 1 + 8#64 = slot s 2 := by
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, slot_add]
    rfl
  unfold leafTrace QEvent.X86_64.callTrace
  apply List.map_congr_left
  intro i member
  have range : ∀ j ∈ QEvent.X86_64.path (reservation q), j < 20 := by
    unfold QEvent.X86_64.path
    split <;> decide +kernel
  have bound := range i member
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [QEvent.X86_64.eventAt, QEvent.X86_64.inputAddr, QEvent.X86_64.outputAddr,
      QEvent.X86_64.stateAddr, QEvent.X86_64.appendAddress, rdi, rsi, rdx, rsp, queueWord, sum]

theorem leaf_retires {base : Addr} {s t : Cpu} {trace : List Event}
    (run : QEvent.X86_64.Retires (callee base) trace s t)
    (code : ∀ ev ∈ trace, Span (callee base) QEvent.X86_64.image.length ev.1) :
    Retires base trace s t := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (.callee (code _ (by simp)) one) (ih (fun e he => code e (by simp [he])))

theorem append_trace {base : Addr} {s t u : Cpu} {xs ys : List Event}
    (left : Retires base xs s t) (right : Retires base ys t u) :
    Retires base (xs ++ ys) s u := by
  induction left with
  | done => exact right
  | next one _ ih => exact .next one (ih right)

private theorem toRuns {base : Addr} {s t : Cpu} {events : List Event}
    (run : QEvent.X86_64.Retires base events s t) : QEvent.X86_64.Runs base events.length s t := by
  induction run with
  | done => exact .refl _
  | next one _ ih =>
    cases one with
    | exec i running fetched => exact .step running fetched ih

theorem sameLeaf {base : Addr} {s t u : Cpu} {q : Input}
    (e : QEvent.X86_64.Entry base s (reservation q))
    (l : QEvent.X86_64.Run base s (reservation q) t)
    (r : QEvent.X86_64.Run base s (reservation q) u) : t = u := by
  obtain ⟨center, _, _, _, uniq, _⟩ := QEvent.X86_64.equal.termination base s (reservation q) e
  exact (uniq t (by simpa [QEvent.X86_64.callTrace] using toRuns l)).trans
    (uniq u (by simpa [QEvent.X86_64.callTrace] using toRuns r)).symm

theorem leaf_run {base : Addr} {s : Cpu} {q : Input} (e : Entry base s q) :
    let ready := afterSetup s
    ∃ mid, Retires base (leafTrace base s q) ready mid ∧
      mid.rip = resume base ∧ mid.ms = none ∧ mid.regs.rsp = frame s ∧
      mid.regs.rax = status q ∧
      mid.mem = QEvent.X86_64.referenceMemory ready (reservation q) ∧
      QEvent.X86_64.Run (callee base) ready (reservation q) mid := by
  have ent := leaf_entry e
  obtain ⟨mid, ran, statusWord, memory⟩ := QEvent.X86_64.equal.reference _ _ _ ent
  obtain ⟨ret, retRan, pc, sp, live, _⟩ := QEvent.X86_64.equal.abi _ _ _ ent
  have same := sameLeaf ent ran retRan
  subst ret
  obtain ⟨_, _, _, _, _, _, rsp, mem⟩ := setup_effect e
  refine ⟨mid, ?_, ?_, live, ?_, ?_, memory, ran⟩
  · rw [← leaf_trace e]
    apply leaf_retires ran
    intro ev inside
    have fits : ∀ i ∈ QEvent.X86_64.path (reservation q),
        QEvent.X86_64.offsets[i]! < QEvent.X86_64.image.length := by
      unfold QEvent.X86_64.path
      split <;> decide +kernel
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp inside
    exact ⟨_, fits i member, rfl⟩
  · rw [pc, mem, rsp, savedResume]
  · rw [sp, rsp]
    exact (frame_offset s 0).symm.trans (BitVec.add_zero _)
  · simpa [QEvent.status, status, reservation_fits q e.queueLayout] using statusWord

end Libp2p.QClose.X86_64
