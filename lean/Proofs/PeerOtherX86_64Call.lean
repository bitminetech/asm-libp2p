import Proofs.PeerOtherX86_64Loop

namespace Libp2p.PeerOther.X86_64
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
    have bound20 : i < 20 := bound
    have offset : offsets[i]! ∈ offsets := by rw [getElem!_pos offsets i bound]; exact List.getElem_mem bound
    have hit := fetch_site base s i bound loaded (by simpa only [getElem!_pos offsets i bound] using pc)
    have before : s.rip ≠ stop := pc ▸ outside _ offset
    exact .next ⟨i, bound20⟩ before live hit permits executable
      (by change FirstReturn rights base stop (step instructions[i]! s) _ _
          rw [getElem!_pos instructions i (show i < instructions.length from bound20)]
          have effect : step instructions[i] s = stepEffect s i := instruction_effect ⟨i, bound20⟩ s live
          exact effect.symm ▸ ih next finishes)

private theorem preservedStep (s : Cpu) (back : Val) (i : Nat) (bound : i < 20) :
    Preserved s (stepEffectWith back s i) := by
  have casesOf : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨
      i = 19 := by omega
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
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

private theorem stackStep (s : Cpu) (back : Val) (i : Nat) (bound : i < 19) :
    (stepEffectWith back s i).regs.rsp = s.regs.rsp := by
  have casesOf : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [stepEffectWith, load, cmp, branch, zero, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.setReg, Cpu.undefBit, Regs.set, Cpu.halt]
  all_goals (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

theorem roll_stack (s : Cpu) (path : List Nat) (bounds : ∀ i ∈ path, i < 19) :
    (roll s path).regs.rsp = s.regs.rsp := by
  induction path generalizing s with
  | nil => rfl
  | cons i rest ih =>
    exact (ih _ (fun j h => bounds j (by simp [h]))).trans (stackStep s backDelta i (bounds i (by simp)))

theorem scanSites_bounded (s : Cpu) (count : Nat) : ∀ i ∈ scanSites s count, i < 19 := by
  have each (work : Cpu) : ∀ i ∈ (scanSegment work).sites, i < 19 :=
    fun i h => Nat.lt_of_le_of_lt ((segment_covered work i h).2) (by decide)
  induction count generalizing s with
  | zero => exact each s
  | succ n ih =>
    intro i member
    simp only [scanSites] at member
    split at member
    · exact (List.mem_append.mp member).elim (each s i) (ih _ i)
    · exact each s i member

theorem scanSites_length (s : Cpu) (count : Nat) : (scanSites s count).length ≤ 11 * (count + 1) := by
  have each (work : Cpu) : (scanSegment work).sites.length ≤ 11 := by
    unfold scanSegment
    dsimp only
    split <;> try split <;> try split <;> try split
    all_goals simp
  induction count generalizing s with
  | zero => exact each s
  | succ n ih =>
    simp only [scanSites]
    split
    · rw [List.length_append]
      have a := each s
      have b := ih (roll s (scanSegment s).sites)
      omega
    · have a := each s
      omega

theorem patchOutside (m : Mem) (p value a : Val) (apart : ¬Region p 8 a) :
    (m.writeSize .q p value).read a = m.read a :=
  writeN_outside _ _ _ _ _ (fun i hi eq => apart ⟨i, hi, eq⟩)

set_option linter.unusedSimpArgs false in
theorem setupLocated {rights : Rights} {base : Val} {s : Cpu} {extent table excluded : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table excluded rows) :
    Located rights base s [0,1,2,3] := by
  have pc := entry.entry
  have live := entry.live
  have image := entry.codeImage
  have offset := entry.readOffset
  have count := entry.readCount
  have key := entry.readKey
  have skip := entry.readExclusion
  have exec (i : Fin 20) := entry.code i
  simp [Located, offsets, permits, stepEffectWith, load, Cpu.setReg, Cpu.setRip,
    Regs.set, Value.writeView, BitVec.add_assoc, pc, live, image, offset, count, key, skip]
  repeat' apply And.intro
  · exact offset
  · simpa [offsets, BitVec.add_assoc] using exec ⟨0, by decide⟩
  · exact count
  · simpa [offsets, BitVec.add_assoc] using exec ⟨1, by decide⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨2, by decide⟩
  · exact skip
  · simpa [offsets, BitVec.add_assoc] using exec ⟨3, by decide⟩

set_option linter.unusedSimpArgs false in
theorem setupState {rights : Rights} {base : Val} {s : Cpu} {extent table excluded : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table excluded rows) :
    let t := roll s [0,1,2,3]
    t.rip = base + 21#64 ∧ t.ms = none ∧ t.mem = s.mem ∧ t.regs.rdi = s.regs.rdi ∧
    t.regs.rdx = s.regs.rdx ∧ t.regs.rsp = s.regs.rsp ∧
    t.regs.rax = BitVec.ofNat 64 table ∧ t.regs.rcx = BitVec.ofNat 64 rows.length ∧
    t.regs.r8 = s.mem.readSize .q s.regs.rsi ∧ t.regs.r9 = BitVec.ofNat 64 excluded := by
  have pc := entry.entry
  have live := entry.live
  have offset := entry.headerOffset
  have count := entry.headerCount
  have skip := entry.excludedRead
  simp [roll, stepEffectWith, load, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
    BitVec.add_assoc, pc, live, offset, count, skip]
  exact ⟨offset, count, skip⟩

private theorem resultCode {rights : Rights} {base : Val} {s : Cpu}
    {extent table excluded : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table excluded rows) (v : Val) :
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
    {extent table excluded : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table excluded rows) (v : Val) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  exact patchOutside _ _ _ _ (fun overlaps => (entry.outputSeparate _ overlaps).2.2.2 ⟨i, hi, rfl⟩)

set_option linter.unusedSimpArgs false in
theorem exitLocated {rights : Rights} {base : Val} {s t : Cpu}
    {extent table excluded : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table excluded rows)
    (pc : t.rip = base + 60#64) (live : t.ms = none) (memory : t.mem = s.mem)
    (out : t.regs.rdx = s.regs.rdx) (stack : t.regs.rsp = s.regs.rsp) :
    Located rights base t [17,18,19] := by
  have code := entry.codeImage
  have patched := resultCode entry t.regs.rax
  have output := entry.writeResult
  have link := entry.readReturn
  have exec (i : Fin 20) := entry.code i
  simp [Located, offsets, permits, stepEffectWith, zero, Cpu.setReg, Cpu.setRip,
    Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView, BitVec.add_assoc, pc, live,
    memory, out, stack, code, patched, output, link]
  refine ⟨?_, ?_, ?_⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨17, by decide⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨18, by decide⟩
  · simpa [offsets, BitVec.add_assoc] using exec ⟨19, by decide⟩

set_option linter.unusedSimpArgs false in
theorem exitState {rights : Rights} {base : Val} {s t : Cpu}
    {extent table excluded : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table excluded rows) (memory : t.mem = s.mem)
    (out : t.regs.rdx = s.regs.rdx) (stack : t.regs.rsp = s.regs.rsp) (live : t.ms = none) :
    let final := roll t [17,18,19]
    final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
    final.mem = s.mem.writeSize .q s.regs.rdx t.regs.rax ∧ final.regs.rax = 0#64 ∧
    final.regs.rsp = s.regs.rsp + 8#64 := by
  have link := resultReturn entry t.regs.rax
  have canonical := entry.canonicalRet
  simp [roll, stepEffectWith, zero, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Regs.set, Value.writeView, memory, out, stack, live, link, canonical]
  exact (show Value.trunc .d 0 = 0 from by decide +kernel)

theorem call {rights : Rights} {base : Val} {s : Cpu}
    {extent table excluded : Nat} {rows : List Entry}
    (entry : Boundary rights base s extent table excluded rows) :
    ∃ final, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s
      (publicTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
        (s.mem.readSize .q s.regs.rsi) excluded table rows) final ∧
      (publicTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
        (s.mem.readSize .q s.regs.rsi) excluded table rows).length ≤ 11 * (rows.length + 1) + 7 ∧
      final.regs.rax = 0#64 ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧ Preserved s final ∧
      final.mem = s.mem.writeSize .q s.regs.rdx
        (BitVec.ofNat 64 (reference (s.mem.readSize .q s.regs.rsi) excluded table rows)) := by
  let initial := roll s [0,1,2,3]
  let path := scanSites initial rows.length
  let after := roll initial path
  have setup := setupLocated entry
  obtain ⟨atLoop, liveLoop, memoryLoop, stateLoop, outLoop, rspLoop, cursor, remaining, key, skip⟩ := setupState entry
  have tableFits := entry.geometry.tableFits
  have extentFits := entry.geometry.endFits
  have countFits : rows.length < 2^64 := by
    have countBound : rows.length ≤ 65536 := entry.geometry.countFits
    omega
  obtain ⟨exceptIndex, exceptWord⟩ := entry.excludedSlot
  have exceptFits : excluded < 2^64 := by
    rw [exceptWord]
    have := (record_bounds entry.geometry exceptIndex.isLt).2.2.2
    omega
  have tableReadable : TableAt rights initial.mem initial.regs.rdi table rows := by
    rw [memoryLoop, stateLoop]
    exact entry.records
  obtain ⟨checked, atExit, memoryExit, liveExit, outExit, value, observed⟩ :=
    scan_execution rights base initial rows table excluded entry.branches entry.code
      (by rw [memoryLoop]; exact entry.codeImage) atLoop liveLoop tableReadable cursor skip remaining
      (by omega) exceptFits countFits
  have totalMem : after.mem = s.mem := memoryExit.trans memoryLoop
  have totalOut : after.regs.rdx = s.regs.rdx := outExit.trans outLoop
  have totalRsp : after.regs.rsp = s.regs.rsp := (roll_stack initial path (scanSites_bounded initial rows.length)).trans rspLoop
  have tail := exitLocated entry atExit liveExit totalMem totalOut totalRsp
  have ready : Located rights base s ([0,1,2,3] ++ (path ++ [17,18,19])) := by
    apply setup.append
    exact checked.append tail
  obtain ⟨ret, live, memFinal, status, stack⟩ := exitState entry totalMem totalOut totalRsp liveExit
  have finalSame : roll s ([0,1,2,3] ++ (path ++ [17,18,19])) = roll after [17,18,19] := by
    rw [roll_append, roll_append]
  have returns : (roll s ([0,1,2,3] ++ (path ++ [17,18,19]))).rip = s.mem.readSize .q s.regs.rsp := by
    rw [finalSame]
    exact ret
  have run := ready.firstReturn returns entry.externalReturn
  have frame := ready.preserved
  rw [finalSame] at run frame
  have traceBound : path.length ≤ 11 * (rows.length + 1) := scanSites_length initial rows.length
  have traceEq : eventPath s ([0,1,2,3] ++ (path ++ [17,18,19])) =
      publicTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp
        (s.mem.readSize .q s.regs.rsi) excluded table rows := by
    rw [eventPath_append, eventPath_append, observed, stateLoop, key]
    have entryPC := entry.entry
    have headEvents : eventPath s [0,1,2,3] = setupTrace base s.regs.rdi s.regs.rsi := by
      simp [eventPath, setupTrace, observationAt, stepEffectWith, load, Cpu.setReg, Cpu.setRip,
        Regs.set, Value.writeView, entryPC, BitVec.add_assoc, instructions, sites]
    have tailPC : after.rip = base + 60#64 := atExit
    have tailEvents : eventPath after [17,18,19] = exitTrace base s.regs.rdx s.regs.rsp := by
      simp [eventPath, exitTrace, observationAt, stepEffectWith, zero, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView, tailPC, totalOut, totalRsp,
        BitVec.add_assoc, instructions, sites]
    rw [headEvents, tailEvents]
    rfl
  refine ⟨_, traceEq ▸ run, ?_, status, live, stack, frame, ?_⟩
  · rw [← traceEq, eventPath_length]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · rw [memFinal, value, key, search_reference]

end Libp2p.PeerOther.X86_64
