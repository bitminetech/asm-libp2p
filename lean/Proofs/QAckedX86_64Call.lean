import Proofs.QAckedX86_64Trace

namespace Libp2p.QAcked.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open QStreamBind (stateStartField stateCountField mapField)

variable [placement : Placement]

set_option maxHeartbeats 1500000

omit placement in
theorem frame_nat (s : Cpu) (has : 112 ≤ s.regs.rsp.toNat) :
    (frame s).toNat = s.regs.rsp.toNat - 112 := by
  unfold frame
  rw [BitVec.toNat_sub]
  have bound := s.regs.rsp.isLt
  change (2 ^ 64 - 112 + s.regs.rsp.toNat) % 2^64 = _
  have eq : 2^64 - 112 + s.regs.rsp.toNat = (s.regs.rsp.toNat - 112) + 2^64 := by omega
  rw [eq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

omit placement in
theorem slot_nat (s : Cpu) (has : 112 ≤ s.regs.rsp.toNat) (i : Fin 15) :
    (slot s i).toNat = s.regs.rsp.toNat - 112 + 8 * i.val := by
  unfold slot
  rw [BitVec.toNat_add, frame_nat s has, BitVec.toNat_ofNat]
  have sp := s.regs.rsp.isLt
  have iBound := i.isLt
  rw [Nat.mod_eq_of_lt (by omega : 8 * i.val < 2^64), Nat.mod_eq_of_lt (by omega)]

omit placement in
theorem slots_apart (s : Cpu) (i j : Fin 15) (diff : i ≠ j) : Disjoint (slot s i) 8 (slot s j) 8 := by
  rintro a ⟨x, hx, ax⟩ ⟨y, hy, ay⟩
  have add : frame s + BitVec.ofNat 64 (8 * i.val + x) =
      frame s + BitVec.ofNat 64 (8 * j.val + y) := by
    simpa only [slot, BitVec.ofNat_add, BitVec.add_assoc] using ax.symm.trans ay
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s)).mp add)
  have hi : 8 * i.val + x < 2^64 := by have := i.isLt; omega
  have hj : 8 * j.val + y < 2^64 := by have := j.isLt; omega
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at same
  exact diff (Fin.ext (by omega))

omit placement in
theorem slot_within {s : Cpu} (i : Fin 15) {a : Val}
    (member : Span (slot s i) 8 a) : Span (frame s) 120 a :=
  subspan (show 8 * i.val + 8 ≤ 120 by have := i.isLt; omega) member

omit placement in
theorem plainApart {p q : Val} {n m : Nat} (apart : Disjoint p n q m) :
    QStreamOf.X86_64.SpanApart p n q m := by
  intro i j eq
  exact apart _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, eq⟩

omit placement in
theorem read_agree {m n : Mem} {p : Val} {size : Size}
    (h : Agree m n p size.bytes) : m.readSize size p = n.readSize size p :=
  Mem.readN_congr _ _ _ _ (fun i hi => h _ ⟨i, hi, rfl⟩)

omit placement in
theorem input_spent (base : Val) (s : Cpu) :
    (spent base s 8).readSize .q (slot s 5) = s.mem.readSize .q (ack s) := by
  have mem : spent base s 8 =
      ((spent base s 6).writeSize .q (slot s 5) (s.mem.readSize .q (ack s))).writeSize .q
        (slot s 0) (base + 46#64) := rfl
  rw [mem]
  exact (read_agree (Agree.writeWord (fun _ _ => rfl) (slots_apart s 5 0 (by decide)))).trans
    (readSize_writeSize_q _ _ _)

omit placement in
theorem continuation_word (base : Val) (s : Cpu) :
    (spent base s 8).readSize .q (frame s) = base + 46#64 := by
  have start : frame s = slot s 0 := by simp [slot]
  rw [start]
  change ((spent base s 7).writeSize .q (slot s 0) (base + 46#64)).readSize .q (slot s 0) = _
  exact readSize_writeSize_q _ _ _

theorem lookup_entry {base : Val} {s t : Cpu} {q : QStreamOf.Lookup}
    (entry : Entry base s q) (ready : Prepared base s t) :
    QStreamOf.X86_64.Entry (leaf base) t q := by
  have limit := s.regs.rsp.isLt
  have stack := entry.stackExtent
  have alignment := entry.stackAligned
  have addr (off : Nat) : QStreamOf.X86_64.stateAddr t off = field s off := by
    unfold QStreamOf.X86_64.stateAddr field
    rw [ready.state]
  have agree (off n : Nat) (h : off + n ≤ q.extent) : Agree t.mem s.mem (field s off) n := by
    rw [ready.mem]
    intro p inside
    exact spent_agree base s 8 entry.stateFrame p (subspan h inside)
  have input : QStreamOf.X86_64.inputAddr t = slot s 5 := ready.input
  have output : QStreamOf.X86_64.outputAddr t = slot s 6 := ready.output
  have stackCanon (i : Fin 15) (j : Fin 8) : canonical (slot s i + BitVec.ofNat 64 j.val) = true := by
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.stackCanonical ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
  have qExtent : 2008 ≤ q.extent := by
    have h := q.layout.streams.startAfterHeader
    have b := q.layout.streams.inState
    change 2008 ≤ q.geometry.start at h
    omega
  refine {
    loaded := ready.mem.symm ▸ spent_leaf entry 8
    running := ready.running
    pc := ready.code
    stateSpan := ready.state.symm ▸ entry.stateExtent
    inputSpan := ?_
    outputSpan := ?_
    stateAligned := ready.state.symm ▸ entry.nodeAligned
    inputAligned := ?_
    outputAligned := ?_
    stackAligned := ?_
    stackCanonical := ?_
    returnCanonical := ?_
    missCanonical := entry.missCanonical
    hitCanonical := entry.hitCanonical
    returnOutside := ?_
    outputState := ?_
    outputInput := ?_
    outputStack := ?_
    outputCode := ?_
    stateCanonical := ?_
    inputCanonical := ?_
    outputCanonical := ?_
    handleWord := ?_
    countWord := ?_
    startWord := ?_
    mapWord := ?_
    indexWord := ?_
    liveWord := ?_
    idWord := ?_
  }
  · rw [input, slot_nat s stack.1]; change s.regs.rsp.toNat - 112 + 40 + 8 ≤ 2^64; omega
  · rw [output, slot_nat s stack.1]; change s.regs.rsp.toNat - 112 + 48 + 8 ≤ 2^64; omega
  · rw [input, slot_nat s stack.1]; change (s.regs.rsp.toNat - 112 + 40) % 8 = 0; omega
  · rw [output, slot_nat s stack.1]; change (s.regs.rsp.toNat - 112 + 48) % 8 = 0; omega
  · rw [ready.stack, frame_nat s stack.1]; omega
  · intro j
    rw [ready.stack]
    exact entry.stackCanonical ⟨j.val, by have := j.isLt; omega⟩
  · rw [ready.mem, ready.stack, continuation_word]
    exact entry.resumeCanonical
  · intro off inside same
    rw [ready.mem, ready.stack, continuation_word] at same
    have bound : ∀ i ∈ QStreamOf.X86_64.offsets, i < QStreamOf.X86_64.image.length := by decide +kernel
    exact entry.codeSeparate _ ⟨46, by change 46 < 104; decide, rfl⟩ ⟨off, bound _ inside, same⟩
  · rw [output, ready.state]
    exact plainApart fun a stack state => entry.stateFrame a state (slot_within 6 stack)
  · rw [output, input]
    exact plainApart (slots_apart s 6 5 (by decide))
  · rw [output, ready.stack, show frame s = slot s 0 by simp [slot]]
    exact plainApart (slots_apart s 6 0 (by decide))
  · rw [output]
    exact plainApart fun a stack code => entry.calleeFrame a code (slot_within 6 stack)
  · intro i h
    rw [addr]
    exact entry.nodeCanonical i h
  · intro i
    rw [input]
    exact stackCanon 5 i
  · intro i
    rw [output]
    exact stackCanon 6 i
  · rw [input, ready.mem, input_spent, entry.handleWord]
  · rw [addr, read_agree (size := .q) (agree stateCountField 8 (by change 1328 ≤ q.extent; omega))]
    exact entry.countWord
  · rw [addr, read_agree (size := .q) (agree stateStartField 8 (by change 1320 ≤ q.extent; omega))]
    exact entry.startWord
  · rw [addr, read_agree (size := .q) (agree mapField 8 (by change 1496 ≤ q.extent; omega))]
    exact entry.mapWord
  · intro h
    rw [addr, read_agree (size := .d) (agree q.mapWord 4 (q.map_fits h).1)]
    exact entry.indexWord h
  · intro h
    have fits := (q.record_fits h).2.1
    rw [addr, read_agree (size := .d) (agree (q.slot + QStreamOf.liveField) 4
      (by unfold QStreamOf.liveField; omega))]
    exact entry.liveWord h
  · intro h live
    rw [addr, read_agree (size := .q) (agree (q.slot + QStreamOf.idField) 8 (q.record_fits h).2.1)]
    exact entry.idWord h live

theorem lookup_trace {base : Val} {s t : Cpu} (q : QStreamOf.Lookup) (ready : Prepared base s t) :
    QStreamOf.X86_64.callTrace (leaf base) t q = lookupTrace base s q := by
  unfold QStreamOf.X86_64.callTrace lookupTrace
  apply List.map_congr_left
  intro i _
  unfold QStreamOf.X86_64.eventAt
  simp [QStreamOf.X86_64.stateAddr, QStreamOf.X86_64.inputAddr, QStreamOf.X86_64.outputAddr,
    ready.state, ready.input, ready.output, ready.stack]

end Libp2p.QAcked.X86_64
