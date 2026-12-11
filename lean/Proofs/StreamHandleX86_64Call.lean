import Proofs.StreamHandleX86_64Memory
import Proofs.HandleX86_64Equal

namespace Libp2p.StreamHandle.X86_64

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
    (agree : Agree m n base Handle.X86_64.image.length)
    (loaded : Handle.X86_64.ImageLoaded base n) : Handle.X86_64.ImageLoaded base m := by
  unfold Handle.X86_64.ImageLoaded Handle.X86_64.memoryImage at *
  refine Eq.trans ?_ loaded
  apply List.map_congr_left
  intro i within
  rw [agree _ ⟨i, List.mem_range.mp within, rfl⟩]

theorem leaf_entry {base : Val} {s : Cpu} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Handle.X86_64.Entry (leaf base) (afterSetup s) extent (leafSelection pick) := by
  obtain ⟨_, pc, running, state, desc, output, stack, mem⟩ := checked_setup entry
  have savedReturn : (afterSetup s).mem.readSize .q (afterSetup s).regs.rsp = base + 49#64 := by
    rw [mem, stack, ← slot3 s]
    exact spent_read base s 3
  refine
    { loaded := ?_
      running := running
      pc := pc
      stateAligned := by rw [state]; exact entry.stateAligned
      descriptorAligned := ?_
      outputAligned := by rw [output]; exact entry.outputAligned
      stateReadable := by rw [state]; exact entry.stateReadable
      descriptorReadable := ?_
      outputWritable := by rw [output]; exact entry.outputWritable
      stackReadable := ?_
      stateExtent := by rw [state]; exact entry.stateExtent
      descriptorExtent := ?_
      outputExtent := by rw [output]; exact entry.outputExtent
      stackAligned := ?_
      descriptor0 := ?_
      descriptor1 := ?_
      descriptor2 := ?_
      outputSeparate := ?_
      stackSeparate := ?_
      codeSeparate := ?_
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
    exact (spent_read base s 0).trans entry.offsetWord
  · change (afterSetup s).mem.readSize .q ((afterSetup s).regs.rsi + 8#64) = _
    rw [mem, desc, ← slot1 s]
    exact (spent_read base s 1).trans entry.tableWord
  · change (afterSetup s).mem.readSize .q ((afterSetup s).regs.rsi + 16#64) = _
    rw [mem, desc, ← slot2 s, spent_read]
    exact (leaf_offset_scale pick).symm
  · rw [state, output, desc]
    rintro a ⟨i, atOut⟩
    have out : Span s.regs.rdx 8 a := ⟨i.val, i.isLt, atOut⟩
    constructor
    · rintro ⟨j, hit⟩
      exact entry.outputState a out ⟨j.val, j.isLt, hit⟩
    · rintro ⟨j, hit⟩
      rw [wordInFrame] at hit
      exact entry.outputFrame a out ⟨40 + j.val, by have := j.isLt; omega, hit⟩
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
    have valid : ∀ n ∈ Handle.X86_64.offsets, n < Handle.X86_64.image.length := by decide +kernel
    exact entry.codeSeparate _ ⟨49, show 49 < 54 by decide, rfl⟩ ⟨i, valid i member, eq⟩

theorem callee_value {base : Val} {s : Cpu} {pick : Selection extent}
    (entry : Entry base s extent pick) :
    Handle.X86_64.result (afterSetup s) (leafSelection pick) = result s pick := by
  obtain ⟨_, _, _, state, _, _, _, mem⟩ := checked_setup entry
  unfold Handle.X86_64.result Handle.X86_64.header
  rw [state, mem, leaf_reference]
  have fits := (Libp2p.Slot.record_range pick.table pick.valid pick.inside).2.2.1
  have apart : Disjoint (s.regs.rdi + inputOffset pick) 4 (privateStack s) 72 := by
    intro a field outside
    exact entry.stateFrame a (subspan (by have := fits; omega) field) outside
  have h := spent_agree base s apart
  have unchanged : (spent base s).readSize .d (s.regs.rdi + inputOffset pick) =
      s.mem.readSize .d (s.regs.rdi + inputOffset pick) :=
    Mem.readN_congr _ _ _ 4 (fun i hi => h _ ⟨i, hi, rfl⟩)
  change expected pick (((spent base s).readSize .d (s.regs.rdi + inputOffset pick)).setWidth 32) = _
  rw [unchanged]
  rfl

theorem append {base : Val} {a b c : Cpu} {front tail : List Handle.X86_64.Event}
    (one : Retires base front a b) (other : Retires base tail b c) :
    Retires base (front ++ tail) a c := by
  induction one with
  | done => exact other
  | next step _ ih => exact .next step (ih other)

private theorem leaf_steps {base : Val} {a b : Cpu} {events : List Handle.X86_64.Event}
    (run : Handle.X86_64.Retires (leaf base) events a b)
    (mapped : ∀ event ∈ events, Span (leaf base) Handle.X86_64.image.length event.1) :
    Retires base events a b := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.callee (mapped _ List.mem_cons_self) step)
      (ih (fun e hidden => mapped e (List.mem_cons_of_mem _ hidden)))

private theorem leaf_trace_mapped {base : Val} {s : Cpu} {pick : Handle.Selection extent}
    {event : Handle.X86_64.Event} (member : event ∈ Handle.X86_64.trace (leaf base) s pick) :
    Span (leaf base) Handle.X86_64.image.length event.1 := by
  obtain ⟨i, active, rfl⟩ := List.mem_map.mp member
  have bound := List.mem_range.mp active
  have valid : ∀ j : Fin 12, Handle.X86_64.offsets[j.val]! < Handle.X86_64.image.length := by decide +kernel
  exact ⟨_, valid ⟨i,bound⟩, rfl⟩

theorem called {base : Val} {s : Cpu} {pick : Selection extent} (entry : Entry base s extent pick) :
    let t := Handle.X86_64.finalState (afterSetup s)
    Retires base (setupTrace base s ++ Handle.X86_64.trace (leaf base) (afterSetup s)
      (leafSelection pick)) s t ∧ t.rip = base + 49#64 ∧ t.regs.rsp = frame s ∧ t.ms = none ∧
      t.regs.rax = 0 ∧ t.mem = returnMemory base s pick := by
  obtain ⟨setup, _, _, _, _, output, stack, mem⟩ := checked_setup entry
  obtain ⟨run, zero, returned, sp, live, memory, _, _, _⟩ := Handle.X86_64.refinement (leaf_entry entry)
  have next : (afterSetup s).mem.readSize .q (afterSetup s).regs.rsp = base + 49#64 := by
    rw [mem, stack, ← slot3 s]
    exact spent_read base s 3
  have frameEq : privateStack s + 8#64 = frame s := by
    have origin := frame_offset s 0
    change frame s + 0#64 = privateStack s + 8#64 at origin
    rw [BitVec.add_zero] at origin
    exact origin.symm
  refine ⟨append setup (leaf_steps run (fun _ h => leaf_trace_mapped h)), returned.trans next,
    ?_, live, zero, ?_⟩
  · rw [sp, stack]
    exact frameEq
  · rw [memory, Handle.X86_64.referenceMemory, output, callee_value entry, mem]
    rfl

end Libp2p.StreamHandle.X86_64
