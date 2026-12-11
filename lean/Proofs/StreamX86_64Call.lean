import Proofs.StreamX86_64Setup
import Proofs.SlotX86_64Equal

namespace Libp2p.Stream.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)

variable [placement : Placement]

omit placement in
private theorem private_nat (s : Cpu) (fits : 64 ≤ s.regs.rsp.toNat) :
    (privateStack s).toNat = s.regs.rsp.toNat - 64 := by
  change (s.regs.rsp - 64#64).toNat = _
  exact BitVec.toNat_sub_of_le fits

omit placement in
private theorem descriptor_nat (s : Cpu) (fits : 64 ≤ s.regs.rsp.toNat) :
    (descriptor s).toNat = s.regs.rsp.toNat - 24 := by
  rw [← slot0 s]
  change (privateStack s + 40#64).toNat = _
  rw [BitVec.toNat_add, private_nat s fits]
  change (s.regs.rsp.toNat - 64 + 40) % 2^64 = _
  have bound := s.regs.rsp.isLt
  omega

omit placement in
private theorem wordInFrame (s : Cpu) (bytes : Fin 24) :
    descriptor s + BitVec.ofNat 64 bytes.val =
      privateStack s + BitVec.ofNat 64 (40 + bytes.val) := by
  rw [← slot0 s]
  change privateStack s + 40#64 + BitVec.ofNat 64 bytes.val = _
  rw [BitVec.ofNat_add, BitVec.add_assoc]

omit placement in
private theorem leaf_loaded {base : Val} {m n : Mem}
    (agree : Agree m n base Slot.X86_64.image.length)
    (loaded : Slot.X86_64.ImageLoaded base n) : Slot.X86_64.ImageLoaded base m := by
  unfold Slot.X86_64.ImageLoaded Slot.X86_64.memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i within
  rw [agree _ ⟨i, List.mem_range.mp within, rfl⟩]

theorem leaf_entry {base : Val} {s : Cpu} {g : Geometry}
    (entry : Entry base s extent g) :
    Slot.X86_64.Entry (leaf base) (afterSetup s) extent (slotTable g) := by
  obtain ⟨_, pc, running, state, desc, input, output, stack, mem⟩ := checked_setup entry
  have savedReturn : (afterSetup s).mem.readSize .q (afterSetup s).regs.rsp = base + 53#64 := by
    rw [mem, stack, ← slot3 s]
    exact spent_read base s 3
  refine
    { valid := valid_slot entry.valid
      loaded := ?_
      running := running
      pc := pc
      stateAligned := by rw [state]; exact entry.stateAligned
      descriptorAligned := ?_
      handleAligned := by rw [input]; exact entry.inputAligned
      outputAligned := by rw [output]; exact entry.outputAligned
      stateReadable := by rw [state]; exact entry.stateReadable
      descriptorReadable := ?_
      handleReadable := by rw [input]; exact entry.inputReadable
      outputWritable := by rw [output]; exact entry.outputWritable
      stackReadable := ?_
      stateExtent := by rw [state]; exact entry.stateExtent
      descriptorExtent := ?_
      handleExtent := by rw [input]; exact entry.inputExtent
      outputExtent := by rw [output]; exact entry.outputExtent
      stackAligned := ?_
      descriptor0 := ?_
      descriptor1 := ?_
      descriptor2 := ?_
      outputSeparate := ?_
      stackSeparate := ?_
      codeSeparate := ?_
      skipCanonical := entry.leafSkipCanonical
      returnCanonical := ?_
      returnOutside := ?_ }
  · rw [mem]
    exact leaf_loaded (spent_agree base s entry.calleeFrame) entry.callee
  · rw [desc, descriptor_nat s entry.frameExtent.1]
    have aligned := entry.alignedStack
    have fits := entry.frameExtent.1
    omega
  · intro i
    rw [desc, wordInFrame]
    exact entry.frameAccessible ⟨40 + i.val, by have := i.isLt; omega⟩
  · intro i
    rw [stack]
    exact entry.frameAccessible ⟨i.val, by have := i.isLt; omega⟩
  · rw [desc, descriptor_nat s entry.frameExtent.1]
    have bound := s.regs.rsp.isLt
    omega
  · rw [stack, private_nat s entry.frameExtent.1]
    have aligned := entry.alignedStack
    have fits := entry.frameExtent.1
    omega
  · rw [mem, desc, ← slot0 s]
    exact (spent_read base s 0).trans entry.startWord
  · change (afterSetup s).mem.readSize .q ((afterSetup s).regs.rsi + 8#64) = _
    rw [mem, desc, ← slot1 s]
    exact (spent_read base s 1).trans entry.countWord
  · change (afterSetup s).mem.readSize .q ((afterSetup s).regs.rsi + 16#64) = _
    rw [mem, desc, ← slot2 s, spent_read]
    rfl
  · rw [state, output, desc, input]
    rintro a ⟨i, atOut⟩
    have out : Span s.regs.rdx 8 a := ⟨i.val, i.isLt, atOut⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨j, hit⟩
      exact entry.outputState a out ⟨j.val, j.isLt, hit⟩
    · rintro ⟨j, hit⟩
      rw [wordInFrame] at hit
      exact entry.outputFrame a out ⟨40 + j.val, by have := j.isLt; omega, hit⟩
    · rintro ⟨j, hit⟩
      exact entry.outputInput a out ⟨j.val, j.isLt, hit⟩
  · rw [output, stack]
    intro i j eq
    exact entry.outputFrame _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, by have := j.isLt; omega, eq⟩
  · rw [output]
    intro i j eq
    exact entry.outputCallee _ ⟨i.val, i.isLt, rfl⟩ ⟨j.val, j.isLt, eq⟩
  · rw [savedReturn]
    exact entry.resumePC
  · rw [savedReturn]
    intro i member eq
    have valid : ∀ n ∈ Slot.X86_64.offsets, n < Slot.X86_64.image.length := by decide +kernel
    exact entry.codeSeparate _ ⟨53, show 53 < 58 by decide, rfl⟩ ⟨i, valid i member, eq⟩

private theorem input_stable {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    (spent base s).readSize .q s.regs.rsi = s.mem.readSize .q s.regs.rsi :=
  Mem.readN_congr _ _ _ 8 (fun i hi => spent_agree base s e.inputFrame _ ⟨i, hi, rfl⟩)

private theorem state_stable {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {off : Nat} (fits : off + 8 ≤ extent) :
    (spent base s).readSize .q (s.regs.rdi + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) := by
  have agree := spent_agree base s e.stateFrame
  exact Mem.readN_congr _ _ _ 8 (fun i hi => agree _ (subspan fits ⟨i, hi, rfl⟩))

theorem callee_value {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Slot.X86_64.result (afterSetup s) (slotTable g) = result s g := by
  obtain ⟨_, _, _, state, _, input, _, _, mem⟩ := checked_setup e
  unfold Slot.X86_64.result Slot.X86_64.headerAt Slot.X86_64.handle result
  rw [state, mem, input, input_stable e, lookup_eq_slot]
  unfold Slot.lookup
  split
  · rename_i inRange
    dsimp only
    rw [state_stable e (Slot.record_range (slotTable g) (valid_slot e.valid) inRange).2.2.1]
  · rfl

theorem append {base : Val} {a b c : Cpu} {front tail : List Slot.X86_64.Event}
    (one : Retires base front a b) (other : Retires base tail b c) :
    Retires base (front ++ tail) a c := by
  induction one with
  | done => exact other
  | next step _ ih => exact .next step (ih other)

private theorem leaf_steps {base : Val} {a b : Cpu} {events : List Slot.X86_64.Event}
    (run : Slot.X86_64.Retires (leaf base) events a b)
    (mapped : ∀ event ∈ events, Span (leaf base) Slot.X86_64.image.length event.1) :
    Retires base events a b := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.callee (mapped _ List.mem_cons_self) step)
      (ih (fun e hidden => mapped e (List.mem_cons_of_mem _ hidden)))

private theorem leaf_trace_mapped {base : Val} {s : Cpu} {table : Slot.Table}
    {event : Slot.X86_64.Event} (member : event ∈ Slot.X86_64.trace (leaf base) s table) :
    Span (leaf base) Slot.X86_64.image.length event.1 := by
  obtain ⟨i, active, rfl⟩ := List.mem_map.mp member
  have bound : i < 17 := by
    unfold Slot.X86_64.path at active
    by_cases index : Slot.low32 (Slot.X86_64.handle s) < Slot.countWord table <;>
      by_cases gen : Slot.low32 (Slot.X86_64.header s table) = Slot.high32 (Slot.X86_64.handle s) <;>
      by_cases live : Slot.high32 (Slot.X86_64.header s table) = 0 <;>
      simp [Slot.X86_64.beforeRange, Slot.X86_64.indexed, Slot.X86_64.matched,
        Slot.X86_64.epilogue, index, gen, live] at active <;> omega
  have valid : ∀ j : Fin 17, Slot.X86_64.offsets[j.val]! < Slot.X86_64.image.length := by decide +kernel
  exact ⟨_, valid ⟨i,bound⟩, rfl⟩

theorem leaf_trace {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) :
    Slot.X86_64.trace (leaf base) (afterSetup s) (slotTable g) = leafTrace base s g := by
  obtain ⟨_, _, _, node, desc, inp, out, sp, mem⟩ := checked_setup e
  unfold leafTrace Slot.X86_64.trace
  have h : Slot.X86_64.handle (afterSetup s) = s.mem.readSize .q s.regs.rsi := by
    unfold Slot.X86_64.handle
    rw [inp, mem, input_stable e]
  have handleExpected : Slot.X86_64.handle
      (let regs := { s.regs with rsi := descriptor s, rdx := s.regs.rsi, rcx := s.regs.rdx, rsp := privateStack s }; { s with regs }) = s.mem.readSize .q s.regs.rsi := rfl
  rw [Slot.X86_64.path, Slot.X86_64.path, h, handleExpected]
  have place (site : Nat) : Slot.X86_64.expect (leaf base) (afterSetup s) (slotTable g) site =
      Slot.X86_64.expect (leaf base)
        { s with regs := { s.regs with
            rsi := descriptor s
            rdx := s.regs.rsi
            rcx := s.regs.rdx
            rsp := privateStack s } } (slotTable g) site := by
    unfold Slot.X86_64.expect
    congr 1
    split <;> simp only [inp, desc, out, sp, node, h, handleExpected]
  rw [show Slot.X86_64.expect (leaf base) (afterSetup s) (slotTable g) = _ from funext place]

  split
  · rename_i inRange
    obtain ⟨off, fits, _, eq⟩ := Slot.indexed_offset (slotTable g) (valid_slot e.valid) _ inRange
    have header : Slot.X86_64.header (afterSetup s) (slotTable g) =
        s.mem.readSize .q (s.regs.rdi + Slot.offsetWord (slotTable g) (s.mem.readSize .q s.regs.rsi)) := by
      unfold Slot.X86_64.header Slot.X86_64.headerAt
      rw [h, eq, node, mem, state_stable e fits]
    rw [header]
    rfl
  · rfl

theorem called {base : Val} {s : Cpu} {g : Geometry} (entry : Entry base s extent g) :
    let t := Slot.X86_64.finalState (afterSetup s) (slotTable g)
    Retires base (setupTrace base s ++ leafTrace base s g) s t ∧ t.rip = base + 53#64 ∧ t.regs.rsp = frame s ∧ t.ms = none ∧
      t.regs.rax = 0 ∧ t.mem = returnMemory base s g := by
  obtain ⟨setup, _, _, _, _, _, output, stack, mem⟩ := checked_setup entry
  obtain ⟨run, zero, returned, sp, live, memory, _, _, _⟩ := Slot.X86_64.refinement (leaf_entry entry)
  have next : (afterSetup s).mem.readSize .q (afterSetup s).regs.rsp = base + 53#64 := by
    rw [mem, stack, ← slot3 s]
    exact spent_read base s 3
  have frameEq : privateStack s + 8#64 = frame s := by
    have origin := frame_offset s 0
    change frame s + 0#64 = privateStack s + 8#64 at origin
    rw [BitVec.add_zero] at origin
    exact origin.symm
  have body := leaf_steps run (fun _ h => leaf_trace_mapped h)
  rw [leaf_trace entry] at body
  refine ⟨append setup body, returned.trans next,
    ?_, live, zero, ?_⟩
  · rw [sp, stack]
    exact frameEq
  · rw [memory, Slot.X86_64.referenceMemory, output, callee_value entry, mem]
    rfl

end Libp2p.Stream.X86_64
