import Requirements.ListOutboundARM64

namespace Libp2p.ListOutbound.ARM64

open Arm64
set_option maxRecDepth 4096

def afterIndex (s : State) : State := (s.writeReg64 .x1 (indexWord s)).advancePC
def afterList (s : State) : State := ((afterIndex s).writeReg64 .x0 (peerNumber s)).advancePC
def afterTable (s : State) : State := ((afterList s).writeReg64 .x1 (tableStart s)).advancePC
def afterTableBase (s : State) : State :=
  ((afterTable s).writeReg64 .x1 (s.readReg64 x2 + tableStart s)).advancePC
def afterStride (s : State) : State := ((afterTableBase s).writeReg64 x2 184).advancePC
def afterPeer (s : State) : State :=
  ((afterStride s).writeReg64 .x0 (s.readReg64 x2 + tableStart s + peerNumber s * 184)).advancePC
def afterFlags (s : State) : State :=
  ((afterPeer s).writeReg64 .x0 (s.mem.read64 (flagsAddress s))).advancePC
def afterMask (s : State) : State := ((afterFlags s).writeReg64 .x0 (resultWord s)).advancePC
def afterOutput (s : State) : State := ((afterMask s).setMem (resultMemory s)).advancePC
def afterStatus (s : State) : State := ((afterOutput s).writeReg64 .x0 0).advancePC
def afterReturn (s : State) : State := (afterStatus s).setPC (s.readReg64 .lr)

theorem effects {base : Address} {count extent : Nat} {s : State} (entry : Entry base count extent s) :
    (program base).evalInst instructions[0]! s = afterIndex s ∧
    (program base).evalInst instructions[1]! (afterIndex s) = afterList s ∧
    (program base).evalInst instructions[2]! (afterList s) = afterTable s ∧
    (program base).evalInst instructions[3]! (afterTable s) = afterTableBase s ∧
    (program base).evalInst instructions[4]! (afterTableBase s) = afterStride s ∧
    (program base).evalInst instructions[5]! (afterStride s) = afterPeer s ∧
    (program base).evalInst instructions[6]! (afterPeer s) = afterFlags s ∧
    (program base).evalInst instructions[7]! (afterFlags s) = afterMask s ∧
    (program base).evalInst instructions[8]! (afterMask s) = afterOutput s ∧
    (program base).evalInst instructions[9]! (afterOutput s) = afterStatus s ∧
    (program base).evalInst instructions[10]! (afterStatus s) = afterReturn s := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · change (if !s.mem.canRead (s.readReg64 .x1 + 0) 8 then _ else _) = _
    simp [entry.indexReadable, afterIndex, indexWord, Memory.readSized, State.writeReg]
  · change (if !s.mem.canRead (listCell s) 4 then _ else _) = _
    rw [entry.listReadable]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    simp [afterList, afterIndex, peerNumber, listCell, extendVal, Memory.readSized,
      State.advancePC, State.readReg64, State.writeReg64, State.writeReg, RegFile.read, RegFile.write]
  · change (if !s.mem.canRead (tableField s) 8 then _ else _) = _
    simp only [entry.tableReadable, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  · change ((afterTable s).writeReg64 .x1
      (evalAddSub .W64 .ADD (afterTable s |>.readReg64 x2) (tableStart s <<< (0 : Nat)) none).1).advancePC = _
    have add (a b : Address) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
      change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
      rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
      simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
    rw [add, BitVec.shiftLeft_zero]
    rfl
  · rfl
  · change (if !s.mem.canRead (flagsAddress s) 8 then _ else _) = _
    simp only [entry.flagsReadable, Bool.not_true, Bool.false_eq_true, if_false]
    rfl
  · change ((afterFlags s).writeReg64 .x0 (s.mem.read64 (flagsAddress s) &&& outboundMask)).advancePC = _
    rw [mask_outcome]
    rfl
  · change (if !s.mem.canWrite (s.readReg64 x3 + 0) 8 then _ else _) = _
    rw [show s.readReg64 x3 + 0 = s.readReg64 x3 from BitVec.add_zero _, entry.outputWritable]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [show (afterMask s).readReg64 x3 + 0 = (afterMask s).readReg64 x3 from BitVec.add_zero _]
    rfl

private theorem store_preserves_image {base : Address} {count extent : Nat} {s : State}
    (entry : Entry base count extent s) : HasImage base (resultMemory s) := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.loaded i
  have cell (j : Fin 4) :
      (resultMemory s).cells (atSite base i + BitVec.ofNat 64 j.val) =
        s.mem.cells (atSite base i + BitVec.ofNat 64 j.val) := by
    have apart (k : Nat) (hk : k < 8) :
        atSite base i + BitVec.ofNat 64 j.val ≠ s.readReg64 x3 + BitVec.ofNat 64 k := by
      intro hit
      apply entry.separate _ ⟨k, hk, hit⟩
      refine Or.inr (Or.inr (Or.inr ⟨4 * i.val + j.val, by have bound : i.val < 11 := i.isLt; omega, ?_⟩))
      simp only [atSite, BitVec.ofNat_add, BitVec.add_assoc]
    simp only [resultMemory, Memory.write64, Memory.write8,
      if_neg (apart 0 (by decide)), if_neg (apart 1 (by decide)),
      if_neg (apart 2 (by decide)), if_neg (apart 3 (by decide)),
      if_neg (apart 4 (by decide)), if_neg (apart 5 (by decide)),
      if_neg (apart 6 (by decide)), if_neg (apart 7 (by decide))]
  have h0 : (resultMemory s).cells (atSite base i) = s.mem.cells (atSite base i) := by simpa using cell 0
  have h1 : (resultMemory s).cells (atSite base i + 1#64) = s.mem.cells (atSite base i + 1#64) := cell 1
  have h2 : (resultMemory s).cells (atSite base i + 2#64) = s.mem.cells (atSite base i + 2#64) := cell 2
  have h3 : (resultMemory s).cells (atSite base i + 3#64) = s.mem.cells (atSite base i + 3#64) := cell 3
  change s.mem.canExec (atSite base i) 4 = true at exec
  change s.mem.read32 (atSite base i) = _ at word
  refine ⟨align, ?_, ?_⟩
  · change (resultMemory s).canExec (atSite base i) 4 = true
    simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using exec
  · change (resultMemory s).read32 (atSite base i) = _
    simpa [Memory.read32, Memory.read8, h0, h1, h2, h3] using word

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

theorem first_return {base : Address} {count extent : Nat} {s : State}
    (entry : Entry base count extent s) :
    StepsUntil (program base) (fun t => t.pc = s.readReg64 .lr) s (afterReturn s) ∧
    FetchedTrace base (callTrace base s) s (afterReturn s) ∧
    (afterReturn s).mem = resultMemory s ∧ (afterReturn s).sp = s.sp ∧
    (afterReturn s).pstate = s.pstate ∧ (afterReturn s).readReg64 .x0 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := effects entry
  have written := store_preserves_image entry
  have pc0 : s.pc = atSite base 0 := by simpa [atSite] using entry.pc
  have pc1 : (afterIndex s).pc = atSite base 1 := by
    change (s).pc + 4#64 = _
    rw [pc0, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc2 : (afterList s).pc = atSite base 2 := by
    change (afterIndex s).pc + 4#64 = _
    rw [pc1, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc3 : (afterTable s).pc = atSite base 3 := by
    change (afterList s).pc + 4#64 = _
    rw [pc2, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc4 : (afterTableBase s).pc = atSite base 4 := by
    change (afterTable s).pc + 4#64 = _
    rw [pc3, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc5 : (afterStride s).pc = atSite base 5 := by
    change (afterTableBase s).pc + 4#64 = _
    rw [pc4, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc6 : (afterPeer s).pc = atSite base 6 := by
    change (afterStride s).pc + 4#64 = _
    rw [pc5, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc7 : (afterFlags s).pc = atSite base 7 := by
    change (afterPeer s).pc + 4#64 = _
    rw [pc6, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc8 : (afterMask s).pc = atSite base 8 := by
    change (afterFlags s).pc + 4#64 = _
    rw [pc7, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc9 : (afterOutput s).pc = atSite base 9 := by
    change (afterMask s).pc + 4#64 = _
    rw [pc8, atSite, atSite, BitVec.add_assoc]
    rfl
  have pc10 : (afterStatus s).pc = atSite base 10 := by
    change (afterOutput s).pc + 4#64 = _
    rw [pc9, atSite, atSite, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · apply prepend (s := s) 0 entry.loaded entry.running pc0 e0 (entry.returnOutside 0)
    apply prepend (s := afterIndex s) 1 entry.loaded entry.running pc1 e1 (entry.returnOutside 1)
    apply prepend (s := afterList s) 2 entry.loaded entry.running pc2 e2 (entry.returnOutside 2)
    apply prepend (s := afterTable s) 3 entry.loaded entry.running pc3 e3 (entry.returnOutside 3)
    apply prepend (s := afterTableBase s) 4 entry.loaded entry.running pc4 e4 (entry.returnOutside 4)
    apply prepend (s := afterStride s) 5 entry.loaded entry.running pc5 e5 (entry.returnOutside 5)
    apply prepend (s := afterPeer s) 6 entry.loaded entry.running pc6 e6 (entry.returnOutside 6)
    apply prepend (s := afterFlags s) 7 entry.loaded entry.running pc7 e7 (entry.returnOutside 7)
    apply prepend (s := afterMask s) 8 entry.loaded entry.running pc8 e8 (entry.returnOutside 8)
    apply prepend (s := afterOutput s) 9 written entry.running pc9 e9 (entry.returnOutside 9)
    apply prepend (s := afterStatus s) 10 written entry.running pc10 e10 (entry.returnOutside 10)
    constructor
  · change FetchedTrace base [eventAt base s 0, eventAt base s 1, eventAt base s 2, eventAt base s 3, eventAt base s 4, eventAt base s 5, eventAt base s 6, eventAt base s 7, eventAt base s 8, eventAt base s 9, eventAt base s 10] s (afterReturn s)
    apply trace_prepend (s := s) 0 entry.loaded entry.running pc0 e0 (by change s.mem.canRead (s.readReg64 .x1 + 0#64) 8 = true; simpa using entry.indexReadable)
    · apply Prod.ext
      · exact pc0
      · change some (⟨s.readReg64 .x1 + 0#64, 8, false⟩ : DataAccess) = some ⟨s.readReg64 .x1, 8, false⟩
        rw [BitVec.add_zero]
    apply trace_prepend (s := afterIndex s) 1 entry.loaded entry.running pc1 e1 entry.listReadable
    · apply Prod.ext
      · exact pc1
      · rfl
    apply trace_prepend (s := afterList s) 2 entry.loaded entry.running pc2 e2 entry.tableReadable
    · apply Prod.ext
      · exact pc2
      · rfl
    apply trace_prepend (s := afterTable s) 3 entry.loaded entry.running pc3 e3 trivial
    · apply Prod.ext
      · exact pc3
      · rfl
    apply trace_prepend (s := afterTableBase s) 4 entry.loaded entry.running pc4 e4 trivial
    · apply Prod.ext
      · exact pc4
      · rfl
    apply trace_prepend (s := afterStride s) 5 entry.loaded entry.running pc5 e5 trivial
    · apply Prod.ext
      · exact pc5
      · rfl
    apply trace_prepend (s := afterPeer s) 6 entry.loaded entry.running pc6 e6 entry.flagsReadable
    · apply Prod.ext
      · exact pc6
      · rfl
    apply trace_prepend (s := afterFlags s) 7 entry.loaded entry.running pc7 e7 trivial
    · apply Prod.ext
      · exact pc7
      · rfl
    apply trace_prepend (s := afterMask s) 8 entry.loaded entry.running pc8 e8 (by change s.mem.canWrite (s.readReg64 x3 + 0#64) 8 = true; simpa using entry.outputWritable)
    · apply Prod.ext
      · exact pc8
      · change some (⟨s.readReg64 x3 + 0#64, 8, true⟩ : DataAccess) = some ⟨s.readReg64 x3, 8, true⟩
        rw [BitVec.add_zero]
    apply trace_prepend (s := afterOutput s) 9 written entry.running pc9 e9 trivial
    · apply Prod.ext
      · exact pc9
      · rfl
    apply trace_prepend (s := afterStatus s) 10 written entry.running pc10 e10 trivial
    · apply Prod.ext
      · exact pc10
      · rfl
    exact .done _

theorem list_offset (s : State) :
    listCell s = s.readReg64 .x0 + BitVec.ofNat 64 (4 * (indexWord s).toNat) := by
  unfold listCell
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul, BitVec.ofNat_toNat]
  change s.readReg64 .x0 + indexWord s * 4 = s.readReg64 .x0 + 4 * indexWord s
  rw [BitVec.mul_comm (indexWord s)]

theorem flags_offset (s : State) :
    flagsAddress s = s.readReg64 x2 + BitVec.ofNat 64
      (PeerAt.slotOffset (tableStart s).toNat (peerNumber s).toNat + flagsOffset) := by
  unfold flagsAddress flagsOffset
  rw [BitVec.ofNat_add, ← PeerAt.scalarOffset]
  simp only [BitVec.add_assoc]
  rfl

theorem trace_access_within {base : Address} {count extent : Nat} {s : State}
    (entry : Entry base count extent s) (event : Access) (seen : event ∈ callTrace base s)
    (access : DataAccess) (data : event.2 = some access) (i : Nat) (inside : i < access.size) :
    let a := access.address + BitVec.ofNat 64 i
    if access.writes then Span (s.readReg64 x3) 8 a
    else Span (s.readReg64 .x1) 8 a ∨ Span (s.readReg64 .x0) extent a ∨
      Span (s.readReg64 x2) (stateBytes s) a := by
  obtain ⟨site, _, rfl⟩ := List.mem_map.mp seen
  have sites : site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
      site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨ site.val = 10 := by
    have small := site.isLt
    omega
  simp only [eventAt] at data
  rcases sites with h | h | h | h | h | h | h | h | h | h | h <;>
    simp only [h, Option.some.injEq, reduceCtorEq] at data
  · subst access
    exact Or.inl ⟨i, inside, rfl⟩
  · subst access
    have fit := list_entry_fits entry.layout
    exact Or.inr (Or.inl ⟨4 * (indexWord s).toNat + i, by change i < 4 at inside; omega, by
      rw [list_offset, BitVec.add_assoc, ← BitVec.ofNat_add]⟩)
  · subst access
    have header := entry.layout.table.offsetAfterHeader
    have table := entry.layout.table.tableFits
    exact Or.inr (Or.inr ⟨1328 + i, by
      change i < 8 at inside
      unfold PeerAt.stateHeaderSize at header
      omega, by unfold tableField; rw [BitVec.add_assoc, show (1328 : Address) = BitVec.ofNat 64 1328 from rfl, ← BitVec.ofNat_add]⟩)
  · subst access
    have fit := flags_fit entry.layout
    exact Or.inr (Or.inr ⟨PeerAt.slotOffset (tableStart s).toNat (peerNumber s).toNat +
      flagsOffset + i, by change i < 8 at inside; omega, by
      rw [flags_offset, BitVec.add_assoc, ← BitVec.ofNat_add]⟩)
  · subst access
    exact ⟨i, inside, rfl⟩

theorem matches_reference {s : State} {list : List UInt32} {table : List (BitVec 64)}
    (selected : list[(indexWord s).toNat]? = some (UInt32.ofBitVec (s.mem.read32 (listCell s))))
    (flag : table[(peerNumber s).toNat]? = some (s.mem.read64 (flagsAddress s))) :
    (lookup list table (indexWord s).toNat).map outcome = some (resultWord s) := by
  have peer : (UInt32.ofBitVec (s.mem.read32 (listCell s))).toNat = (peerNumber s).toNat := by
    change (s.mem.read32 (listCell s)).toNat = ((s.mem.read32 (listCell s)).setWidth 64).toNat
    rw [BitVec.toNat_setWidth]
    have bound := (s.mem.read32 (listCell s)).isLt
    rw [Nat.mod_eq_of_lt]
    omega
  unfold lookup
  rw [selected]
  change (table[(UInt32.ofBitVec (s.mem.read32 (listCell s))).toNat]?.bind
    (fun word => some (outbound word))).map outcome = _
  rw [peer, flag]
  rfl

theorem output_frame (s : State) (address : Address)
    (outside : ¬ Span (s.readReg64 x3) 8 address) :
    (afterReturn s).mem.cells address = s.mem.cells address := by
  have apart (i : Nat) (hi : i < 8) :
      address ≠ s.readReg64 x3 + BitVec.ofNat 64 i := fun same => outside ⟨i, hi, same⟩
  change (resultMemory s).cells address = _
  simp only [resultMemory, Memory.write64, Memory.write8,
    if_neg (apart 0 (by decide)), if_neg (apart 1 (by decide)),
    if_neg (apart 2 (by decide)), if_neg (apart 3 (by decide)),
    if_neg (apart 4 (by decide)), if_neg (apart 5 (by decide)),
    if_neg (apart 6 (by decide)), if_neg (apart 7 (by decide))]

theorem permissions_preserved (s : State) (a : Address) :
    (afterReturn s).mem.perm a = s.mem.perm a := by
  change (resultMemory s).perm a = _
  have preserve (m : Memory) (p a : Address) (b : BitVec 8) :
      (m.write8 p b).perm a = m.perm a := by
    by_cases eq : a = p
    · subst a
      simp only [Memory.perm, Memory.write8, Memory.rawPerm]
      cases m.cells p with
      | none => rfl
      | some cell =>
        obtain ⟨permission, byte⟩ := cell
        cases permission <;> rfl
    · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]
  simp only [resultMemory, Memory.write64, preserve]

theorem registers_preserved (s : State) (i : BitVec 5)
    (h0 : i ≠ 0#5) (h1 : i ≠ 1#5) (h2 : i ≠ 2#5) :
    (afterReturn s).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [afterReturn, afterStatus, afterOutput, afterMask, afterFlags, afterPeer,
    afterStride, afterTableBase, afterTable, afterList, afterIndex, State.setPC,
    State.setMem, State.advancePC, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write, h0, h1, h2]

theorem effects_preserved (s : State) :
    (afterReturn s).trace = s.trace ∧ (afterReturn s).status = s.status := ⟨rfl, rfl⟩

end Libp2p.ListOutbound.ARM64
