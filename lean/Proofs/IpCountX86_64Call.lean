import Proofs.IpCountX86_64Loop

namespace Libp2p.IpCount.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation)
open Libp2p.VarintLength.X86_64 (writeN_outside)

theorem Located.firstReturn {rights : Rights} {base stop : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) (finishes : (roll s path).rip = stop)
    (outside : ∀ i ∈ offsets, base + BitVec.ofNat 64 i ≠ stop) :
    FirstReturn rights base stop s (eventPath s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done s finishes
  | cons i rest ih =>
    obtain ⟨bound, pc, permits, loaded, live, executable, next⟩ := ready
    have bound20 : i < 23 := bound
    have offset : offsets[i]! ∈ offsets := by rw [getElem!_pos offsets i bound]; exact List.getElem_mem bound
    have hit := fetch_site base s i bound loaded (by simpa only [getElem!_pos offsets i bound] using pc)
    have before : s.rip ≠ stop := pc ▸ outside _ offset
    exact .next ⟨i, bound20⟩ before live hit permits executable
      (by change FirstReturn rights base stop (step instructions[i]! s) _ _
          rw [getElem!_pos instructions i (show i < instructions.length from bound20)]
          have effect : step instructions[i] s = stepEffect s i := instruction_effect ⟨i, bound20⟩ s live
          exact effect.symm ▸ ih next finishes)

private theorem preservedStep (s : Cpu) (back : Val) (i : Nat) (bound : i < 23) :
    Preserved s (stepEffectWith back s i) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Preserved, stepEffectWith, load, cmp, branch, zero, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Regs.set, Cpu.halt]
  all_goals (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

theorem Preserved.trans {a b c : Cpu} (ab : Preserved a b) (bc : Preserved b c) : Preserved a c := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13⟩ := ab
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13⟩ := bc
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,b7.trans a7,
    b8.trans a8,b9.trans a9,b10.trans a10,b11.trans a11,b12.trans a12,b13.trans a13⟩

theorem Located.preserved {rights : Rights} {base : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) : Preserved s (roll s path) := by
  induction path generalizing s with
  | nil => simp [roll, Preserved]
  | cons i rest ih =>
    obtain ⟨bound, _, _, _, _, _, tail⟩ := ready
    exact (preservedStep s backDelta i bound).trans (ih tail)

private theorem stackStep (s : Cpu) (back : Val) (i : Nat) (bound : i < 22) :
    (stepEffectWith back s i).regs.rsp = s.regs.rsp := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [stepEffectWith, load, cmp, branch, zero, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.setReg, Cpu.undefBit, Regs.set, Cpu.halt]
  all_goals (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

theorem roll_stack (s : Cpu) (path : List Nat) (bounds : ∀ i ∈ path, i < 22) :
    (roll s path).regs.rsp = s.regs.rsp := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih =>
    exact (ih _ (fun j h => bounds j (by simp [h]))).trans (stackStep s backDelta i (bounds i (by simp)))

theorem scanSites_bounded (key : Key) (rows : List Entry) : ∀ i ∈ scanSites key rows, i < 22 := by
  induction rows with
  | nil => simp [scanSites]
  | cons entry rows ih =>
    intro i member
    simp only [scanSites, List.mem_append] at member
    rcases member with first | rest
    · unfold segmentSites at first
      repeat' split at first
      all_goals simp at first; omega
    · exact ih i rest

theorem scanSites_length (key : Key) (rows : List Entry) : (scanSites key rows).length ≤ 14 * rows.length + 2 := by
  induction rows with
  | nil => simp [scanSites]
  | cons entry rows ih =>
    have size : (segmentSites key entry).length ≤ 14 := by
      unfold segmentSites
      repeat' split
      all_goals decide
    simp only [scanSites, List.length_append, List.length_cons]
    omega

theorem patchOutside (m : Mem) (p value a : Val) (apart : ¬Region p 8 a) :
    (m.writeSize .q p value).read a = m.read a :=
  writeN_outside _ _ _ _ _ (fun i hi eq => apart ⟨i, hi, eq⟩)

set_option linter.unusedSimpArgs false in
theorem setupLocated {rights : Rights} {base : Val} {s : Cpu} {extent table : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table rows) :
    Located rights base s [0,1,2,3,4,5] := by
  have pc := entry.entry
  have live := entry.live
  have image := entry.codeImage
  have offset := entry.readOffset
  have count := entry.readCount
  have key := entry.readKey
  have exec (i : Fin 23) := entry.code i
  simp [Located, offsets, permits, stepEffectWith, load, zero, Cpu.setFlags, Cpu.undefBit, Cpu.setReg, Cpu.setRip,
    Regs.set, Value.writeView, BitVec.add_assoc, pc, live, image, offset, count, key, entry.readHigh, entry.readFamily]
  repeat' apply And.intro
  · exact offset
  · simpa [offsets, BitVec.add_assoc] using exec ⟨0, by decide⟩
  · exact count
  · simpa [offsets, BitVec.add_assoc] using exec ⟨1, by decide⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨2, by decide⟩
  · exact entry.readHigh
  · simpa [offsets, BitVec.add_assoc] using exec ⟨3, by decide⟩
  · exact entry.readFamily
  · simpa [offsets, BitVec.add_assoc] using exec ⟨4, by decide⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨5, by decide⟩

set_option linter.unusedSimpArgs false in
theorem setupState {rights : Rights} {base : Val} {s : Cpu} {extent table : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table rows) :
    let t := roll s [0,1,2,3,4,5]
    t.rip = base + 28#64 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs.rdi = s.regs.rdi ∧
    t.regs.rdx = s.regs.rdx ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rax = BitVec.ofNat 64 table ∧ t.regs.rcx = BitVec.ofNat 64 rows.length ∧
    loopKey t = readKey s ∧ t.regs.r9 = 0#64 := by
  have pc := entry.entry
  have live := entry.live
  have offset := entry.headerOffset
  have count := entry.headerCount
  simp [loopKey, readKey, roll, stepEffectWith, load, zero, Cpu.setFlags, Cpu.undefBit, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
    BitVec.add_assoc, pc, live, offset, count]
  exact ⟨offset, count, by decide⟩

private theorem resultCode {rights : Rights} {base : Val} {s : Cpu}
    {extent table : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table rows) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdx v) := by
  unfold ImageLoaded
  rw [← entry.codeImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i inside
  rw [patchOutside]
  intro overlaps
  exact (entry.outputSeparate _ overlaps).1 ⟨i, List.mem_range.mp inside, rfl⟩

private theorem resultReturn {rights : Rights} {base : Val} {s : Cpu}
    {extent table : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table rows) (v : Val) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  exact patchOutside _ _ _ _ (fun overlaps => (entry.outputSeparate _ overlaps).2.2.2 ⟨i, hi, rfl⟩)

set_option linter.unusedSimpArgs false in
theorem exitLocated {rights : Rights} {base : Val} {s t : Cpu}
    {extent table : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table rows)
    (pc : t.rip = base + 75#64) (live : t.ms = none) (memory : t.mem = s.mem)
    (out : t.regs.rdx = s.regs.rdx) (stack : t.regs.rsp = s.regs.rsp) :
    Located rights base t [20,21,22] := by
  have code := entry.codeImage
  have patched := resultCode entry t.regs.r9
  have output := entry.writeResult
  have link := entry.readReturn
  have exec (i : Fin 23) := entry.code i
  simp [Located, offsets, permits, stepEffectWith, zero, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView, BitVec.add_assoc, pc, live,
    memory, out, stack, code, patched, output, link]
  refine ⟨?_, ?_, ?_⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨20, by decide⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨21, by decide⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨22, by decide⟩

set_option linter.unusedSimpArgs false in
theorem exitState {rights : Rights} {base : Val} {s t : Cpu}
    {extent table : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table rows) (memory : t.mem = s.mem)
    (out : t.regs.rdx = s.regs.rdx) (stack : t.regs.rsp = s.regs.rsp) (live : t.ms = none) :
    let final := roll t [20,21,22]
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
    final.mem = s.mem.writeSize .q s.regs.rdx t.regs.r9 ∧ final.regs.rax = 0#64 ∧
    final.regs.rsp = s.regs.rsp + 8#64 := by
  have link := resultReturn entry t.regs.r9
  have canonical := entry.canonicalRet
  simp [roll, stepEffectWith, zero, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Regs.set, Value.writeView, memory, out, stack, live, link, canonical]
  exact (show Value.trunc .d 0 = 0 from by decide +kernel)

theorem call {rights : Rights} {base : Val} {s : Cpu}
    {extent table : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table rows) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s
      (publicTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
        (readKey s) table rows) final ∧
      (publicTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
        (readKey s) table rows).length ≤ 14 * rows.length + 11 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      final.mem = s.mem.writeSize .q s.regs.rdx
        (BitVec.ofNat 64 (reference (readKey s) rows)) := by
  let initial := roll s [0,1,2,3,4,5]
  let path := scanSites (readKey s) rows
  let after := roll initial path
  have setup := setupLocated entry
  obtain ⟨atLoop, liveLoop, memoryLoop, stateLoop, outLoop, rspLoop, cursor, remaining, key, initialTotal⟩ := setupState entry
  have countFits : rows.length < 2^64 := by
    have countBound : rows.length ≤ 65535 := entry.geometry.countFits
    omega
  have tableReadable : TableAt rights initial.mem initial.regs.rdi table rows := by
    rw [memoryLoop, stateLoop]
    exact entry.records
  obtain ⟨checked, atExit, memoryExit, liveExit, outExit, value, observed⟩ :=
    scan_execution rights base initial rows table entry.branches entry.code
      (by rw [memoryLoop]; exact entry.codeImage) atLoop liveLoop tableReadable cursor remaining countFits
  rw [key] at checked atExit memoryExit liveExit outExit value observed
  have totalMem : after.mem = s.mem := memoryExit.trans memoryLoop
  have totalOut : after.regs.rdx = s.regs.rdx := outExit.trans outLoop
  have totalRsp : after.regs.rsp = s.regs.rsp := (roll_stack initial path (scanSites_bounded _ rows)).trans rspLoop
  have tail := exitLocated entry atExit liveExit totalMem totalOut totalRsp
  have ready : Located rights base s ([0,1,2,3,4,5] ++ (path ++ [20,21,22])) := by
    apply setup.append
    exact checked.append tail
  obtain ⟨ret, live, memFinal, status, stack⟩ := exitState entry totalMem totalOut totalRsp liveExit
  have finalSame : roll s ([0,1,2,3,4,5] ++ (path ++ [20,21,22])) = roll after [20,21,22] := by
    rw [roll_append, roll_append]
  have returns : (roll s ([0,1,2,3,4,5] ++ (path ++ [20,21,22]))).rip = s.mem.readSize .q s.regs.rsp := by
    rw [finalSame]
    exact ret
  have run := ready.firstReturn returns entry.externalReturn
  have frame := ready.preserved
  rw [finalSame] at run frame
  have traceBound : path.length ≤ 14 * rows.length + 2 := scanSites_length _ rows
  have traceEq : eventPath s ([0,1,2,3,4,5] ++ (path ++ [20,21,22])) =
      publicTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
        (readKey s) table rows := by
    rw [eventPath_append, eventPath_append, observed, stateLoop]
    have entryPC := entry.entry
    have headEvents : eventPath s [0,1,2,3,4,5] = setupTrace base s.regs.rdi s.regs.rsi := by
      simp [eventPath, setupTrace, observationAt, stepEffectWith, load, Cpu.setReg, Cpu.setRip,
        Regs.set, Value.writeView, entryPC, BitVec.add_assoc, instructions, sites]
    have tailPC : after.rip = base + 75#64 := atExit
    have tailEvents : eventPath after [20,21,22] = exitTrace base s.regs.rdx s.regs.rsp := by
      simp [eventPath, exitTrace, observationAt, stepEffectWith, zero, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView, tailPC, totalOut, totalRsp,
        BitVec.add_assoc, instructions, sites]
    rw [headEvents, tailEvents]
    rfl
  refine ⟨_, traceEq ▸ run, ?_, status, live, stack, frame, ?_⟩
  · rw [← traceEq, eventPath_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [memFinal, value, initialTotal, BitVec.zero_add]

end Libp2p.IpCount.X86_64
