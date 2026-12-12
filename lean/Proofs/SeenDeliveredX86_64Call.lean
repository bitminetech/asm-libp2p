import Proofs.SeenDeliveredX86_64Path
import Models.SeenDelivered
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.SeenDelivered.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region Observation)
open Libp2p.VarintLength.X86_64 (writeN_outside)
set_option linter.unusedSimpArgs false

theorem Located.firstReturn {rights : Rights} {base stop : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) (finishes : (roll s path).rip = stop)
    (outside : ∀ i ∈ offsets, base + BitVec.ofNat 64 i ≠ stop) :
    FirstReturn rights base stop s (eventPath s path) (roll s path) := by
  induction path generalizing s with
  | nil => exact .done s finishes
  | cons i rest ih =>
    obtain ⟨bound, pc, permits, loaded, live, executable, next⟩ := ready
    have bound15 : i < 15 := bound
    have offset : offsets[i]! ∈ offsets := by rw [getElem!_pos offsets i bound]; exact List.getElem_mem bound
    have hit := fetch_site base s i bound loaded (by simpa only [getElem!_pos offsets i bound] using pc)
    have before : s.rip ≠ stop := pc ▸ outside _ offset
    exact .next ⟨i, bound15⟩ before live hit permits executable
      (by change FirstReturn rights base stop (step instructions[i]! s) _ _
          rw [getElem!_pos instructions i (show i < instructions.length from bound15)]
          have effect : step instructions[i] s = stepEffect s i := instruction_effect ⟨i, bound15⟩ s live
          exact effect.symm ▸ ih next finishes)

private theorem preservedStep (s : Cpu) (back : Val) (i : Nat) (bound : i < 15) :
    Preserved s (stepEffectWith back s i) := by
  have casesOf : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
      i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases casesOf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [Preserved, stepEffectWith, load, cmp, branch, zero, putOutput, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.setReg, Cpu.undefBit, Regs.set, Cpu.halt]
  all_goals (try split) <;> (try split) <;> (try cases h : s.ms) <;> simp_all

theorem Preserved.trans {a b c : Cpu} (ab : Preserved a b) (bc : Preserved b c) : Preserved a c := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11⟩ := ab
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11⟩ := bc
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,b7.trans a7,
    b8.trans a8,b9.trans a9,b10.trans a10,b11.trans a11⟩

theorem Located.preserved {rights : Rights} {base : Val} {s : Cpu} {path : List Nat}
    (ready : Located rights base s path) : Preserved s (roll s path) := by
  induction path generalizing s with
  | nil => simp [roll, Preserved]
  | cons i rest ih =>
    obtain ⟨bound, _, _, _, _, _, tail⟩ := ready
    exact (preservedStep s loopDelta i bound).trans (ih tail)

theorem patchOutside (m : Mem) (p value a : Val) (apart : ¬Region p 8 a) :
    (m.writeSize .q p value).read a = m.read a :=
  writeN_outside _ _ _ _ _ (fun i hi eq => apart ⟨i, hi, eq⟩)

private theorem resultCode {rights : Rights} {base : Val} {s : Cpu}
    {rows : List (BitVec 16)}
    (entry : Boundary rights base s rows) (v : Val) :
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
    {rows : List (BitVec 16)}
    (entry : Boundary rights base s rows) (v : Val) :
    (s.mem.writeSize .q s.regs.rdx v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  exact patchOutside _ _ _ _ (fun overlaps => (entry.outputSeparate _ overlaps).2.2.2 ⟨i, hi, rfl⟩)

private theorem positive {n : Nat} (fit : n + 1 < 2^64) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro zero
  have natural := congrArg BitVec.toNat zero
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at natural
  omega

private theorem loopPC (base : Val) : base + 29#64 + loopDelta = base + 7#64 := by
  rw [BitVec.add_assoc]
  congr 1

private def Outcome (rights : Rights) (base query : Val) (s : Slice) (path : List Nat)
    (ret value : Val) : Prop :=
  let f := sliceRoll s path
  sliceLocated rights base s path ∧
    sliceEvents s path = projectedPath base query s.output s.stack s.cursor path ∧
    f.pc = ret ∧ f.slot = 0#64 ∧ f.stack = s.stack + 8 ∧ f.status = none ∧
    f.memory = s.memory.writeSize .q s.output value

private theorem empty_run (rights : Rights) (base query : Val) (s : Slice)
    (pc : s.pc = base + 7#64) (live : s.status = none) (code : ImageLoaded base s.memory)
    (branches : Branches base)
    (write : rights.write s.output 8) (read : rights.read s.stack 8)
    (returnValid : canonical (s.memory.readSize .q s.stack) = true)
    (savedReturn : ∀ value, (s.memory.writeSize .q s.output value).readSize .q s.stack =
      s.memory.readSize .q s.stack)
    (savedCode : ∀ value, ImageLoaded base (s.memory.writeSize .q s.output value))
    (zero : s.count = 0#64) :
    Outcome rights base query s [2,3,12,13,14] (s.memory.readSize .q s.stack) 0 := by
  have missing := branches.missing
  unfold Outcome
  simp [scanSites, membership, sliceLocated, sliceEvents, projectedPath, sliceEvent, projected,
    sliceRoll, opWith, checkedPC, offsets, slicePermits, BitVec.add_assoc,
    zero, pc, live, code, missing, write, read, returnValid, savedReturn, savedCode]

private theorem hit_run (rights : Rights) (base query : Val) (s : Slice) (slot : BitVec 16)
    (pc : s.pc = base + 7#64) (live : s.status = none) (code : ImageLoaded base s.memory)
    (branches : Branches base)
    (write : rights.write s.output 8) (read : rights.read s.stack 8)
    (returnValid : canonical (s.memory.readSize .q s.stack) = true)
    (savedReturn : ∀ value, (s.memory.writeSize .q s.output value).readSize .q s.stack =
      s.memory.readSize .q s.stack)
    (savedCode : ∀ value, ImageLoaded base (s.memory.writeSize .q s.output value))
    (nonzero : s.count ≠ 0#64)
    (slotValue : (s.memory.readSize .w s.cursor).setWidth 16 = slot)
    (slotGrant : rights.read s.cursor 2) (hit : slot.zeroExtend 64 = s.key) :
    Outcome rights base query s [2,3,4,5,6,10,11,13,14] (s.memory.readSize .q s.stack) 1 := by
  have present := branches.present
  have finish := branches.finish
  unfold Outcome
  simp [scanSites, membership_cons, sliceLocated, sliceEvents, projectedPath,
    sliceEvent, projected, sliceRoll, opWith, checkedPC, offsets, slicePermits,
    BitVec.add_assoc, slotValue, slotGrant, nonzero, pc, live, code, hit,
    present, finish, write, read, returnValid, savedReturn, savedCode]

private def missPrefix := [2,3,4,5,6,7,8,9]

private theorem checked_at (s : Slice) (next : Val) (ok : canonical next = true) :
    checkedPC s next = {s with pc := next} := by
  simp [checkedPC, ok]

private theorem branch_op (s : Slice) (delta : Val) :
    opWith delta s 9 = checkedPC s (s.pc + 2#64 + delta) := rfl

private theorem target_add (base : Val) (delta : Val) :
    base + 27#64 + 2#64 + delta = base + 29#64 + delta := by
  rw [BitVec.add_assoc base]
  rfl

private theorem miss_jump (base : Val) (s : Slice) (pc : s.pc = base + 27#64)
    (branches : Branches base) :
    op s 9 = {s with pc := base + 7#64} :=
  (branch_op s loopDelta).trans
    ((congrArg (checkedPC s)
      ((congrArg (fun cp => cp + 2#64 + loopDelta) pc).trans
        ((target_add base loopDelta).trans (loopPC base)))).trans
        (checked_at s (base + 7#64) branches.loop))

private theorem only_step (s : Slice) (i : Nat) : sliceRoll s [i] = op s i := rfl

private theorem miss_fields (base : Val) (s : Slice) (slot : BitVec 16)
    (pc : s.pc = base + 7#64) (live : s.status = none) (branches : Branches base)
    (nonzero : s.count ≠ 0#64)
    (slotValue : (s.memory.readSize .w s.cursor).setWidth 16 = slot)
    (hit : slot.zeroExtend 64 ≠ s.key) :
    let t := sliceRoll s missPrefix
    t.pc = base + 7#64 ∧ t.memory = s.memory ∧ t.status = none ∧
      t.output = s.output ∧ t.stack = s.stack ∧ t.cursor = s.cursor + 2 ∧
      t.count = s.count - 1 ∧ t.key = s.key := by
  let head := [2,3,4,5,6,7,8]
  let beforeJump := sliceRoll s head
  have fields : beforeJump.pc = base + 27#64 ∧ beforeJump.memory = s.memory ∧
      beforeJump.status = none ∧ beforeJump.output = s.output ∧ beforeJump.stack = s.stack ∧
      beforeJump.cursor = s.cursor + 2#64 ∧ beforeJump.count = s.count - 1#64 ∧
      beforeJump.key = s.key := by
    simp [head, beforeJump, sliceRoll, opWith, nonzero, pc, hit, slotValue, BitVec.add_assoc, live]
  obtain ⟨position, mem, status, out, stack, cursor, count, key⟩ := fields
  dsimp only
  rw [show missPrefix = head ++ [9] from rfl, sliceRoll_append]
  have exactJump : sliceRoll beforeJump [9] = {beforeJump with pc := base + 7#64} :=
    (only_step beforeJump 9).trans (miss_jump base beforeJump position branches)
  change (sliceRoll beforeJump [9]).pc = _ ∧ _
  rw [exactJump]
  exact ⟨rfl, mem, status, out, stack, cursor, count, key⟩

private theorem miss_located (rights : Rights) (base : Val) (s : Slice) (slot : BitVec 16)
    (pc : s.pc = base + 7#64) (live : s.status = none) (code : ImageLoaded base s.memory)
    (nonzero : s.count ≠ 0#64) (slotValue : (s.memory.readSize .w s.cursor).setWidth 16 = slot)
    (slotGrant : rights.read s.cursor 2) (hit : slot.zeroExtend 64 ≠ s.key) :
    sliceLocated rights base s missPrefix := by
  simp [missPrefix, sliceLocated, opWith, checkedPC, offsets, slicePermits,
    BitVec.add_assoc, nonzero, pc, hit, slotValue, slotGrant, live, code]

private theorem miss_events (base query : Val) (s : Slice) (slot : BitVec 16)
    (pc : s.pc = base + 7#64) (nonzero : s.count ≠ 0#64)
    (slotValue : (s.memory.readSize .w s.cursor).setWidth 16 = slot)
    (hit : slot.zeroExtend 64 ≠ s.key) :
    sliceEvents s missPrefix = projectedPath base query s.output s.stack s.cursor missPrefix := by
  simp [missPrefix, sliceEvents, sliceEvent, projectedPath, projected, opWith,
    checkedPC, offsets, BitVec.add_assoc, nonzero, pc, hit, slotValue]

private theorem projected_miss (base query output stack cursor : Val) (tail : List Nat) :
    projectedPath base query output stack cursor (missPrefix ++ tail) =
      projectedPath base query output stack cursor missPrefix ++
        projectedPath base query output stack (cursor + 2) tail := by
  simp [missPrefix, projectedPath]

private theorem prepend_miss (rights : Rights) (base query : Val) (s t : Slice)
    (tail : List Nat) (answer : Val)
    (current : sliceLocated rights base s missPrefix)
    (events : sliceEvents s missPrefix = projectedPath base query s.output s.stack s.cursor missPrefix)
    (next : t = sliceRoll s missPrefix) (mem : t.memory = s.memory) (out : t.output = s.output)
    (stack : t.stack = s.stack) (cursor : t.cursor = s.cursor + 2#64)
    (done : Outcome rights base query t tail (s.memory.readSize .q s.stack) answer) :
    Outcome rights base query s (missPrefix ++ tail) (s.memory.readSize .q s.stack) answer := by
  unfold Outcome at done ⊢
  rw [sliceRoll_append, ← next, sliceEvents_append, ← next, projected_miss, events]
  have tailLocated : sliceLocated rights base (sliceRoll s missPrefix) tail := by
    rw [← next]
    exact done.1
  have joined := current.append tailLocated
  rw [mem, out, stack, cursor] at done
  exact ⟨joined, congrArg (List.append _) done.2.1,
    done.2.2.1, done.2.2.2.1, done.2.2.2.2.1, done.2.2.2.2.2.1, done.2.2.2.2.2.2⟩

private structure LoopReady (rights : Rights) (base : Val) (s : Slice) (slots : List (BitVec 16)) : Prop where
  pc : s.pc = base + 7#64
  live : s.status = none
  code : ImageLoaded base s.memory
  count : s.count = BitVec.ofNat 64 slots.length
  fits : slots.length < 2^64
  records : TableAt rights s.memory s.cursor slots
  write : rights.write s.output 8
  read : rights.read s.stack 8
  target : canonical (s.memory.readSize .q s.stack) = true
  savedReturn : ∀ value, (s.memory.writeSize .q s.output value).readSize .q s.stack =
    s.memory.readSize .q s.stack
  savedCode : ∀ value, ImageLoaded base (s.memory.writeSize .q s.output value)

private def LoopResult (rights : Rights) (base query : Val) (s : Slice) (slots : List (BitVec 16)) : Prop :=
  Outcome rights base query s (scanSites s.key slots)
    (s.memory.readSize .q s.stack) (membership s.key slots)

private theorem advance_ready {rights : Rights} {base : Val} {s t : Slice} {slot : BitVec 16}
    {rest : List (BitVec 16)} (ready : LoopReady rights base s (slot :: rest))
    (pc : t.pc = base + 7#64) (live : t.status = none) (mem : t.memory = s.memory)
    (out : t.output = s.output) (stack : t.stack = s.stack)
    (cursor : t.cursor = s.cursor + 2#64) (remaining : t.count = s.count - 1#64) :
    LoopReady rights base t rest := by
  refine ⟨pc, live, mem ▸ ready.code, ?_, ?_, ?_, out ▸ ready.write,
    stack ▸ ready.read, ?_, ?_, ?_⟩
  · rw [remaining, ready.count, List.length_cons, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  · have cap := ready.fits
    simp only [List.length_cons] at cap
    omega
  · rw [mem, cursor]
    exact ready.records.2.2
  · rw [mem, stack]
    exact ready.target
  · rw [mem, out, stack]
    exact ready.savedReturn
  · rw [mem, out]
    exact ready.savedCode

private theorem close_miss {rights : Rights} {base query : Val} {s t : Slice}
    {slot : BitVec 16} {rest : List (BitVec 16)}
    (hit : slot.zeroExtend 64 ≠ s.key)
    (current : sliceLocated rights base s missPrefix)
    (events : sliceEvents s missPrefix = projectedPath base query s.output s.stack s.cursor missPrefix)
    (next : t = sliceRoll s missPrefix) (mem : t.memory = s.memory) (out : t.output = s.output)
    (stack : t.stack = s.stack) (cursor : t.cursor = s.cursor + 2#64) (key : t.key = s.key)
    (done : LoopResult rights base query t rest) : LoopResult rights base query s (slot :: rest) := by
  unfold LoopResult at done ⊢
  rw [key, mem, stack] at done
  rw [scanSites, if_neg hit, membership_cons, if_neg hit]
  exact prepend_miss rights base query s t _ _ current events next mem out stack cursor done

private theorem loop_next {rights : Rights} {base query : Val} {s : Slice} {slot : BitVec 16}
    {rest : List (BitVec 16)} (branches : Branches base)
    (ready : LoopReady rights base s (slot :: rest))
    (recurse : ∀ t, LoopReady rights base t rest → LoopResult rights base query t rest) :
    LoopResult rights base query s (slot :: rest) := by
  have nonzero : s.count ≠ 0#64 := by rw [ready.count]; exact positive ready.fits
  have slotValue := ready.records.1
  have slotGrant := ready.records.2.1
  by_cases hit : slot.zeroExtend 64 = s.key
  · have done := hit_run rights base query s slot ready.pc ready.live ready.code branches
      ready.write ready.read ready.target ready.savedReturn ready.savedCode nonzero slotValue slotGrant hit
    rw [LoopResult, scanSites, if_pos hit, membership_cons, if_pos hit]
    exact done
  · have fields := miss_fields base s slot ready.pc ready.live branches nonzero slotValue hit
    dsimp only at fields
    generalize nextState : sliceRoll s missPrefix = t at fields
    obtain ⟨pc, mem, live, out, stack, cursor, remaining, key⟩ := fields
    have continuation : LoopReady rights base t rest :=
      advance_ready ready pc live mem out stack cursor remaining
    exact close_miss hit (miss_located rights base s slot ready.pc ready.live ready.code
      nonzero slotValue slotGrant hit) (miss_events base query s slot ready.pc nonzero slotValue hit)
      nextState.symm mem out stack cursor key (recurse t continuation)

private theorem loop_run {rights : Rights} {base query : Val} (branches : Branches base)
    (slots : List (BitVec 16)) (s : Slice) (ready : LoopReady rights base s slots) :
    LoopResult rights base query s slots := by
  induction slots generalizing s with
  | nil =>
    exact empty_run rights base query s ready.pc ready.live ready.code branches ready.write
      ready.read ready.target ready.savedReturn ready.savedCode ready.count
  | cons _ _ ih => exact loop_next branches ready ih


theorem call {rights : Rights} {base : Val} {s : Cpu} {slots : List (BitVec 16)}
    (entry : Boundary rights base s slots) :
    let key := s.mem.readSize .q s.regs.rdi
    let trace := publicTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp key slots
    ∃ f, FirstReturn rights base (s.mem.readSize .q s.regs.rsp) s trace f ∧
      f.rip = s.mem.readSize .q s.regs.rsp ∧ f.regs.rax = 0#64 ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧ Preserved s f ∧
      f.mem = s.mem.writeSize .q s.regs.rdx (membership key slots) := by
  let setup := [0,1]
  let t := sliceRoll (slice s) setup
  let body := scanSites (s.mem.readSize .q s.regs.rdi) slots
  let path := setup ++ body
  have address := entry.entry
  have live := entry.live
  have code := entry.codeImage
  have count : s.mem.readSize .q (s.regs.rdi + 8#64) = BitVec.ofNat 64 slots.length := entry.headerCount
  have readCount : rights.read (s.regs.rdi + 8#64) 8 := entry.readCount
  have readKey := entry.readKey
  have init : sliceLocated rights base (slice s) setup := by
    simp [setup, sliceLocated, slice, opWith, offsets, slicePermits, address, live, code, readCount, readKey]
  have cap : slots.length < 2^64 := by
    have limited := entry.geometry.countFits
    unfold capacity at limited
    omega
  have cursor : t.cursor = s.regs.rsi := rfl
  have regs : t.pc = base + 7#64 ∧ t.memory = s.mem ∧ t.status = none ∧
      t.output = s.regs.rdx ∧ t.stack = s.regs.rsp ∧
      t.count = BitVec.ofNat 64 slots.length ∧ t.key = s.mem.readSize .q s.regs.rdi := by
    simp [t, setup, sliceRoll, slice, opWith, BitVec.add_assoc, address, live, count]
  obtain ⟨pc, memory, alive, output, stack, remaining, key⟩ := regs
  have ready : LoopReady rights base t slots :=
    ⟨pc, alive, (by rw [memory]; exact code), remaining, cap,
      (by rw [memory,cursor]; exact entry.records),
      (by rw [output]; exact entry.writeResult), (by rw [stack]; exact entry.readReturn),
      (by rw [memory,stack]; exact entry.canonicalRet),
      (by rw [memory,output,stack]; exact resultReturn entry),
      (by rw [memory,output]; exact resultCode entry)⟩
  have scanned := loop_run (query := s.regs.rdi) entry.branches slots t ready
  unfold LoopResult at scanned
  unfold Outcome at scanned
  simp only [key, memory, output, stack, cursor] at scanned
  obtain ⟨loc, observations, finalPC, finalStatus, finalSP, finalLive, finalMem⟩ := scanned
  have known : ∀ i ∈ path, i < 15 := by
    intro i listed
    simp only [path, setup, List.cons_append, List.nil_append, List.mem_cons] at listed
    rcases listed with rfl | rfl | listed
    · decide
    · decide
    · exact bounded_sites _ _ i listed
  have ready := slice_located (init.append loc) entry.code
  let f := roll s path
  have result := slice_roll s path known
  rw [show path = setup ++ body from rfl, sliceRoll_append] at result
  have eqPC : f.rip = s.mem.readSize .q s.regs.rsp := (congrArg Slice.pc result).trans finalPC
  have eventsEq : eventPath s path =
      publicTrace base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp (s.mem.readSize .q s.regs.rdi) slots := by
    rw [slice_events s path known, show path = setup ++ body from rfl, sliceEvents_append, observations]
    simp [publicTrace, setup, sliceEvents, sliceEvent, slice, opWith, projectedPath,
      projected, offsets, address, BitVec.add_assoc]
  have execution := ready.firstReturn eqPC entry.externalReturn
  rw [eventsEq] at execution
  exact ⟨f, execution, eqPC, (congrArg Slice.slot result).trans finalStatus,
    (congrArg Slice.stack result).trans finalSP, (congrArg Slice.status result).trans finalLive,
    ready.preserved, (congrArg Slice.memory result).trans finalMem⟩

end Libp2p.SeenDelivered.X86_64
