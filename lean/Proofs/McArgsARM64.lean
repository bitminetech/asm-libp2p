import Requirements.McArgsARM64
import Proofs.ShellSizeARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.McArgs.ARM64
open Arm64
open VarintLength.ARM64 (write64_outside write64_commute_patch write8_allPerm)
set_option maxRecDepth 4096

private theorem state_subspan {s : State} {offset : Nat} {a : Address}
    (bound : offset + 8 ≤ stateBytes s)
    (inside : Span (s.readReg64 .x0 + BitVec.ofNat 64 offset) 8 a) :
    Span (s.readReg64 .x0) (stateBytes s) a := by
  obtain ⟨j, hj, rfl⟩ := inside
  exact ⟨offset + j, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem store_frame (s : State) (m : Memory) (i : Fin 4) (a : Address)
    (apart : ¬OutputByte s a) : (storeOutput s m i).cells a = m.cells a :=
  write64_outside m (output s i) a (resultWord s i)
    (fun j hit => apart ⟨i, j.val, j.isLt, hit⟩)

def Agree (m n : Arm64.Memory) (address : BitVec 64) (size : Nat) : Prop :=
  ∀ a, Span address size a → m.cells a = n.cells a

theorem Agree.first {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address (size + 1)) : m.cells address = n.cells address :=
  h address ⟨0, by omega, BitVec.add_zero _ |>.symm⟩

theorem Agree.tail {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address (size + 1)) : Agree m n (address + 1#64) size := by
  intro a member
  obtain ⟨i, bound, rfl⟩ := member
  exact h _ ⟨1 + i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem Agree.read8 {m n : Arm64.Memory} {address : BitVec 64} (h : m.cells address = n.cells address) :
    m.read8 address = n.read8 address := by
  simp only [Arm64.Memory.read8, h]

theorem Agree.allPerm {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) (p : Option Perm → Bool) :
    m.allPerm p address size = n.allPerm p address size := by
  induction size generalizing address with
  | zero => rfl
  | succ size ih => simp only [Arm64.Memory.allPerm, Arm64.Memory.perm,
      h.first, ih h.tail]

theorem Agree.allNoLazyFree {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.allNoLazyFree address size = n.allNoLazyFree address size := by
  induction size generalizing address with
  | zero => rfl
  | succ size ih => simp only [Arm64.Memory.allNoLazyFree, Arm64.Memory.isLazyFree,
      h.first, ih h.tail]

theorem Agree.canRead {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canRead address size = n.canRead address size := by
  simp only [Arm64.Memory.canRead, h.allPerm, h.allNoLazyFree]

theorem Agree.canWrite {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canWrite address size = n.canWrite address size := h.allPerm _

theorem Agree.canExec {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) :
    m.canExec address size = n.canExec address size := h.allPerm _

theorem Agree.atByte {m n : Arm64.Memory} {address : BitVec 64} {size : Nat}
    (h : Agree m n address size) (i : Fin size) :
    m.read8 (address + BitVec.ofNat 64 i.val) = n.read8 (address + BitVec.ofNat 64 i.val) :=
  Agree.read8 (h _ ⟨i.val, i.isLt, rfl⟩)

theorem Agree.read32 {m n : Arm64.Memory} {address : BitVec 64} (h : Agree m n address 4) :
    m.read32 address = n.read32 address := by
  have byte (i : Nat) (hi : i < 4) := h.atByte ⟨i, hi⟩
  simp only [Arm64.Memory.read32, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide)]

theorem Agree.read64 {m n : Arm64.Memory} {address : BitVec 64} (h : Agree m n address 8) :
    m.read64 address = n.read64 address := by
  have byte (i : Nat) (hi : i < 8) := h.atByte ⟨i, hi⟩
  simp only [Arm64.Memory.read64, byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

private theorem store_agree (s : State) (m : Memory) (i : Fin 4) (p : Address) (n : Nat)
    (apart : ∀ a, Span p n a → ¬OutputByte s a) : Agree (storeOutput s m i) m p n := by
  intro a inside
  exact store_frame s m i a (apart a inside)

private theorem store_canWrite (s : State) (m : Memory) (i : Fin 4) (p : Address) (n : Nat) :
    (storeOutput s m i).canWrite p n = m.canWrite p n := by
  simp only [storeOutput, Memory.write64, Memory.canWrite, write8_allPerm]

private theorem store_image {base : Address} {s : State} (entry : Entry base s)
    (m : Memory) (i : Fin 4) (loaded : HasImage base m) :
    HasImage base (storeOutput s m i) := by
  intro site
  obtain ⟨aligned, executable, word⟩ := loaded site
  have agree := store_agree s m i (atSite base site) 4 (by
    intro a h inside
    obtain ⟨j, hj, rfl⟩ := h
    apply entry.separate _ inside
    refine .inr ⟨4 * site.val + j, by have hi : site.val < 11 := site.isLt; omega, ?_⟩
    simp only [atSite, BitVec.ofNat_add, BitVec.add_assoc])
  exact ⟨aligned, agree.canExec.trans executable, agree.read32.trans word⟩

private theorem result_index (s : State) : resultWord s 0 = s.mem.read64 (indexAddress s) := by
  simp [resultWord, description, describe]

private theorem result_slots (s : State) : resultWord s 1 = s.mem.read64 (countAddress s) <<< (1 : Nat) :=
  (shift_slots _).symm

private theorem result_entries (s : State) : resultWord s 2 = s.mem.read64 (entriesAddress s) := by
  simp [resultWord, description, describe]

def afterIndex (s : State) : State := (s.writeReg64 x5 (resultWord s 0)).advancePC
def afterIndexOut (s : State) : State := ((afterIndex s).setMem (storeOutput s s.mem 0)).advancePC
def afterCount (s : State) : State :=
  ((afterIndexOut s).writeReg64 x5 (s.mem.read64 (countAddress s))).advancePC
def afterSlots (s : State) : State := ((afterCount s).writeReg64 x5 (resultWord s 1)).advancePC
def afterSlotsOut (s : State) : State :=
  ((afterSlots s).setMem (storeOutput s (storeOutput s s.mem 0) 1)).advancePC
def afterEntries (s : State) : State := ((afterSlotsOut s).writeReg64 x5 (resultWord s 2)).advancePC
def afterEntriesOut (s : State) : State :=
  ((afterEntries s).setMem (storeOutput s (storeOutput s (storeOutput s s.mem 0) 1) 2)).advancePC
def afterStride (s : State) : State := ((afterEntriesOut s).writeReg64 x5 (resultWord s 3)).advancePC
def afterStrideOut (s : State) : State := ((afterStride s).setMem (resultMemory s)).advancePC
def afterStatus (s : State) : State := ((afterStrideOut s).writeReg64 .x0 0).advancePC
def afterReturn (s : State) : State := (afterStatus s).setPC (s.readReg64 .lr)

theorem output_frame (s : State) (a : Address) (apart : ¬OutputByte s a) :
    (afterReturn s).mem.cells a = s.mem.cells a := by
  change (resultMemory s).cells a = _
  unfold resultMemory
  rw [store_frame _ _ _ _ apart, store_frame _ _ _ _ apart,
    store_frame _ _ _ _ apart, store_frame _ _ _ _ apart]

private theorem load (base : Address) (s : State) (offset : Address)
    (grant : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false x5 (.Offset .x0 offset)) s =
      (s.writeReg64 x5 (s.mem.read64 (s.readReg64 .x0 + offset))).advancePC :=
  ShellSize.ARM64.load base s x5 offset grant

private theorem store (base : Address) (s : State) (r : Reg) (noSP : r ≠ .sp)
    (grant : s.mem.canWrite (s.readReg64 r) 8 = true) :
    (program base).evalInst (.str .X64 x5 (.Offset r 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 r) (s.readReg64 x5))).advancePC :=
  ShellSize.ARM64.store base s x5 r noSP grant

private theorem slots_shift (base : Address) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM x5 x5 63 62) s =
      (s.writeReg64 x5 (s.readReg64 x5 <<< (1 : Nat))).advancePC := by
  have shift (w : Address) : evalBitfield .W64 .UBFM w w 63 62 = w <<< (1 : Nat) := by
    have op : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    simp [evalBitfield, op]
  change (s.writeReg64 x5 (evalBitfield .W64 .UBFM (s.readReg64 x5) (s.readReg64 x5) 63 62)).advancePC = _
  rw [shift]

private theorem grant_after_store {s : State} (m : Memory) (i : Fin 4) (p : Address)
    (apart : ∀ a, Span p 8 a → ¬OutputByte s a) :
    (storeOutput s m i).canRead p 8 = m.canRead p 8 :=
  (store_agree s m i p 8 apart).canRead

private theorem values_after_store {s : State} (m : Memory) (i : Fin 4) (p : Address)
    (apart : ∀ a, Span p 8 a → ¬OutputByte s a) :
    (storeOutput s m i).read64 p = m.read64 p :=
  (store_agree s m i p 8 apart).read64

private theorem count_apart {base : Address} {s : State} (entry : Entry base s) :
    ∀ a, Span (countAddress s) 8 a → ¬OutputByte s a := by
  intro a span out
  exact entry.separate a out (.inl (state_subspan (offset := 1400) (fieldsFit entry.layout).2.1 span))

private theorem entries_apart {base : Address} {s : State} (entry : Entry base s) :
    ∀ a, Span (entriesAddress s) 8 a → ¬OutputByte s a := by
  intro a span out
  exact entry.separate a out (.inl (state_subspan (offset := 1392) (fieldsFit entry.layout).1 span))

private theorem stride_apart {base : Address} {s : State} (entry : Entry base s) :
    ∀ a, Span (strideAddress s) 8 a → ¬OutputByte s a := by
  intro a span out
  exact entry.separate a out (.inl (state_subspan (offset := 1416) (strideFits entry.layout) span))

private theorem stride_grant {base : Address} {s : State} (entry : Entry base s) :
    (afterEntriesOut s).mem.canRead (strideAddress s) 8 = true := by
  change (storeOutput s (storeOutput s (storeOutput s s.mem 0) 1) 2).canRead (strideAddress s) 8 = true
  rw [grant_after_store _ 2 _ (stride_apart entry), grant_after_store _ 1 _ (stride_apart entry),
    grant_after_store _ 0 _ (stride_apart entry), entry.strideReadable]

private theorem eval_steps {base : Address} {s : State} (entry : Entry base s) :
    (program base).evalInst instructions[0]! s = (afterIndex s) ∧
    (program base).evalInst instructions[1]! (afterIndex s) = (afterIndexOut s) ∧
    (program base).evalInst instructions[2]! (afterIndexOut s) = (afterCount s) ∧
    (program base).evalInst instructions[3]! (afterCount s) = (afterSlots s) ∧
    (program base).evalInst instructions[4]! (afterSlots s) = (afterSlotsOut s) ∧
    (program base).evalInst instructions[5]! (afterSlotsOut s) = (afterEntries s) ∧
    (program base).evalInst instructions[6]! (afterEntries s) = (afterEntriesOut s) ∧
    (program base).evalInst instructions[7]! (afterEntriesOut s) = (afterStride s) ∧
    (program base).evalInst instructions[8]! (afterStride s) = (afterStrideOut s) ∧
    (program base).evalInst instructions[9]! (afterStrideOut s) = (afterStatus s) ∧
    (program base).evalInst instructions[10]! (afterStatus s) = (afterReturn s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [show instructions[0]! = .ldr .W64 .X64 false x5 (.Offset .x0 1408) from rfl,
      load base s 1408 entry.indexReadable, afterIndex, result_index]
    rfl
  · exact store base (afterIndex s) .x1 (by decide) (entry.outputWritable 0)
  · have grant : (afterIndexOut s).mem.canRead ((afterIndexOut s).readReg64 .x0 + 1400) 8 = true :=
      (grant_after_store s.mem 0 (countAddress s) (count_apart entry)).trans entry.countReadable
    rw [show instructions[2]! = .ldr .W64 .X64 false x5 (.Offset .x0 1400) from rfl,
      load base _ 1400 grant]
    change ((afterIndexOut s).writeReg64 x5 ((storeOutput s s.mem 0).read64 (countAddress s))).advancePC = _
    rw [values_after_store s.mem 0 _ (count_apart entry)]
    rfl
  · rw [show instructions[3]! = .bitfield .W64 .UBFM x5 x5 63 62 from rfl, slots_shift]
    change ((afterCount s).writeReg64 x5 (s.mem.read64 (countAddress s) <<< (1 : Nat))).advancePC = _
    rw [← result_slots]
    rfl
  · have grant : (afterSlots s).mem.canWrite ((afterSlots s).readReg64 x2) 8 = true :=
      (store_canWrite s s.mem 0 (output s 1) 8).trans (entry.outputWritable 1)
    exact store base (afterSlots s) x2 (by decide) grant
  · have grant : (afterSlotsOut s).mem.canRead ((afterSlotsOut s).readReg64 .x0 + 1392) 8 = true :=
      (grant_after_store (storeOutput s s.mem 0) 1 _ (entries_apart entry)).trans
        ((grant_after_store s.mem 0 _ (entries_apart entry)).trans entry.entriesReadable)
    rw [show instructions[5]! = .ldr .W64 .X64 false x5 (.Offset .x0 1392) from rfl,
      load base _ 1392 grant]
    change ((afterSlotsOut s).writeReg64 x5
      ((storeOutput s (storeOutput s s.mem 0) 1).read64 (entriesAddress s))).advancePC = _
    rw [values_after_store _ 1 _ (entries_apart entry), values_after_store _ 0 _ (entries_apart entry)]
    unfold afterEntries
    rw [result_entries]
  · have grant : (afterEntries s).mem.canWrite ((afterEntries s).readReg64 x3) 8 = true := by
      change (storeOutput s (storeOutput s s.mem 0) 1).canWrite (output s 2) 8 = true
      rw [store_canWrite, store_canWrite, entry.outputWritable]
    exact store base (afterEntries s) x3 (by decide) grant
  · have grant : (afterEntriesOut s).mem.canRead ((afterEntriesOut s).readReg64 .x0 + 1416) 8 = true :=
      stride_grant entry
    rw [show instructions[7]! = .ldr .W64 .X64 false x5 (.Offset .x0 1416) from rfl,
      load base _ 1416 grant]
    change ((afterEntriesOut s).writeReg64 x5
      ((storeOutput s (storeOutput s (storeOutput s s.mem 0) 1) 2).read64 (strideAddress s))).advancePC = _
    rw [values_after_store _ 2 _ (stride_apart entry), values_after_store _ 1 _ (stride_apart entry),
      values_after_store _ 0 _ (stride_apart entry)]
    simp [afterStride, resultWord, description, describe]
  · have grant : (afterStride s).mem.canWrite ((afterStride s).readReg64 x4) 8 = true := by
      change (storeOutput s (storeOutput s (storeOutput s s.mem 0) 1) 2).canWrite (output s 3) 8 = true
      rw [store_canWrite, store_canWrite, store_canWrite, entry.outputWritable]
    exact store base (afterStride s) x4 (by decide) grant

private theorem prepend {base stop : Address} {s t u : State} (site : Site)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = atSite base site)
    (effect : (program base).evalInst instructions[site.val]! s = t)
    (early : stop ≠ atSite base site)
    (suffix : StepsUntil (program base) (fun x => x.pc = stop) t u) :
    StepsUntil (program base) (fun x => x.pc = stop) s u := by
  rw [← effect] at suffix
  apply StepsUntil.step (by rw [pc]; exact Ne.symm early) _ suffix
  apply Step.exec running
  rw [pc, getElem!_pos instructions site.val (show site.val < instructions.length from site.isLt)]
  exact fetch_instruction image site

private theorem trace_prepend {base : Address} {initial s t u : State} {trace : List Access}
    (site : Site) (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = atSite base site)
    (effect : (program base).evalInst instructions[site.val]! s = t)
    (allowed : granted s instructions[site.val]!)
    (observed : observe s instructions[site.val]! = eventAt base initial site)
    (tail : FetchedTrace base trace t u) :
    FetchedTrace base (eventAt base initial site :: trace) s u := by
  rw [← observed]
  apply FetchedTrace.step _ running allowed effect tail
  rw [pc, getElem!_pos instructions site.val (show site.val < instructions.length from site.isLt)]
  exact fetch_instruction image site

theorem first_return {base : Address} {s : State} (entry : Entry base s) :
    StepsUntil (program base) (fun x => x.pc = s.readReg64 .lr) s (afterReturn s) ∧
    FetchedTrace base (callTrace base s) s (afterReturn s) := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := eval_steps entry
  have image0 := entry.loaded
  have image1 := store_image entry s.mem 0 image0
  have image2 := store_image entry _ 1 image1
  have image3 := store_image entry _ 2 image2
  have image4 := store_image entry _ 3 image3
  have pc0 : s.pc = atSite base 0 := by simpa [atSite] using entry.pc
  have pc1 : (afterIndex s).pc = atSite base 1 := by
    change s.pc + 4 = _
    rw [pc0, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc2 : (afterIndexOut s).pc = atSite base 2 := by
    change (afterIndex s).pc + 4 = _
    rw [pc1, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc3 : (afterCount s).pc = atSite base 3 := by
    change (afterIndexOut s).pc + 4 = _
    rw [pc2, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc4 : (afterSlots s).pc = atSite base 4 := by
    change (afterCount s).pc + 4 = _
    rw [pc3, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc5 : (afterSlotsOut s).pc = atSite base 5 := by
    change (afterSlots s).pc + 4 = _
    rw [pc4, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc6 : (afterEntries s).pc = atSite base 6 := by
    change (afterSlotsOut s).pc + 4 = _
    rw [pc5, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc7 : (afterEntriesOut s).pc = atSite base 7 := by
    change (afterEntries s).pc + 4 = _
    rw [pc6, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc8 : (afterStride s).pc = atSite base 8 := by
    change (afterEntriesOut s).pc + 4 = _
    rw [pc7, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc9 : (afterStrideOut s).pc = atSite base 9 := by
    change (afterStride s).pc + 4 = _
    rw [pc8, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc10 : (afterStatus s).pc = atSite base 10 := by
    change (afterStrideOut s).pc + 4 = _
    rw [pc9, atSite, atSite, BitVec.add_assoc]
    rfl
  constructor
  · refine prepend 0 image0 entry.running pc0 e0 (entry.returnOutside 0) ?_
    refine prepend 1 image0 entry.running pc1 e1 (entry.returnOutside 1) ?_
    refine prepend 2 image1 entry.running pc2 e2 (entry.returnOutside 2) ?_
    refine prepend 3 image1 entry.running pc3 e3 (entry.returnOutside 3) ?_
    refine prepend 4 image1 entry.running pc4 e4 (entry.returnOutside 4) ?_
    refine prepend 5 image2 entry.running pc5 e5 (entry.returnOutside 5) ?_
    refine prepend 6 image2 entry.running pc6 e6 (entry.returnOutside 6) ?_
    refine prepend 7 image3 entry.running pc7 e7 (entry.returnOutside 7) ?_
    refine prepend 8 image3 entry.running pc8 e8 (entry.returnOutside 8) ?_
    refine prepend 9 image4 entry.running pc9 e9 (entry.returnOutside 9) ?_
    refine prepend 10 image4 entry.running pc10 e10 (entry.returnOutside 10) ?_
    constructor
  · unfold callTrace
    refine trace_prepend 0 image0 entry.running pc0 e0 ?_ ?_ ?_
    · exact entry.indexReadable
    · change (s.pc, _) = _
      rw [pc0]
      rfl
    refine trace_prepend 1 image0 entry.running pc1 e1 ?_ ?_ ?_
    · change s.mem.canWrite (output s 0 + 0#64) 8 = true
      simpa only [BitVec.add_zero] using entry.outputWritable 0
    · change ((afterIndex s).pc, _) = _
      rw [pc1]
      change (atSite base 1, some (DataAccess.mk (output s 0 + 0#64) 8 true)) = _
      rw [BitVec.add_zero]
      rfl
    refine trace_prepend 2 image1 entry.running pc2 e2 ?_ ?_ ?_
    · exact (grant_after_store s.mem 0 _ (count_apart entry)).trans entry.countReadable
    · change ((afterIndexOut s).pc, _) = _
      rw [pc2]
      rfl
    refine trace_prepend 3 image1 entry.running pc3 e3 ?_ ?_ ?_
    · trivial
    · change ((afterCount s).pc, _) = _
      rw [pc3]
      rfl
    refine trace_prepend 4 image1 entry.running pc4 e4 ?_ ?_ ?_
    · change (storeOutput s s.mem 0).canWrite (output s 1 + 0#64) 8 = true
      rw [BitVec.add_zero, store_canWrite, entry.outputWritable]
    · change ((afterSlots s).pc, _) = _
      rw [pc4]
      change (atSite base 4, some (DataAccess.mk (output s 1 + 0#64) 8 true)) = _
      rw [BitVec.add_zero]
      rfl
    refine trace_prepend 5 image2 entry.running pc5 e5 ?_ ?_ ?_
    · exact (grant_after_store (storeOutput s s.mem 0) 1 _ (entries_apart entry)).trans
        ((grant_after_store s.mem 0 _ (entries_apart entry)).trans entry.entriesReadable)
    · change ((afterSlotsOut s).pc, _) = _
      rw [pc5]
      rfl
    refine trace_prepend 6 image2 entry.running pc6 e6 ?_ ?_ ?_
    · change (storeOutput s (storeOutput s s.mem 0) 1).canWrite (output s 2 + 0#64) 8 = true
      rw [BitVec.add_zero, store_canWrite, store_canWrite, entry.outputWritable]
    · change ((afterEntries s).pc, _) = _
      rw [pc6]
      change (atSite base 6, some (DataAccess.mk (output s 2 + 0#64) 8 true)) = _
      rw [BitVec.add_zero]
      rfl
    refine trace_prepend 7 image3 entry.running pc7 e7 ?_ ?_ ?_
    · exact stride_grant entry
    · change ((afterEntriesOut s).pc, _) = _
      rw [pc7]
      rfl
    refine trace_prepend 8 image3 entry.running pc8 e8 ?_ ?_ ?_
    · change (storeOutput s (storeOutput s (storeOutput s s.mem 0) 1) 2).canWrite (output s 3 + 0#64) 8 = true
      rw [BitVec.add_zero, store_canWrite, store_canWrite, store_canWrite, entry.outputWritable]
    · change ((afterStride s).pc, _) = _
      rw [pc8]
      change (atSite base 8, some (DataAccess.mk (output s 3 + 0#64) 8 true)) = _
      rw [BitVec.add_zero]
      rfl
    refine trace_prepend 9 image4 entry.running pc9 e9 ?_ ?_ ?_
    · trivial
    · change ((afterStrideOut s).pc, _) = _
      rw [pc9]
      rfl
    refine trace_prepend 10 image4 entry.running pc10 e10 ?_ ?_ ?_
    · trivial
    · change ((afterStatus s).pc, _) = _
      rw [pc10]
      rfl
    exact .done _

end Libp2p.McArgs.ARM64
