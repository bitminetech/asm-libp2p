import Proofs.VarintGetX86_64Execution
import Proofs.VarintPutX86_64

namespace Libp2p.VarintGet.X86_64

open X86

def Region (start : Val) (width : Nat) (address : Val) : Prop :=
  ∃ i, i < width ∧ address = start + BitVec.ofNat 64 i

def Output (out addr : Val) : Prop := Region out 8 addr ∨ Region (out + 8) 8 addr

def expectedWords (bytes : List UInt8) : OutputWords :=
  ((reference bytes).words.1.toBitVec, (reference bytes).words.2.toBitVec)

def resultMemory (s : Cpu) (bytes : List UInt8) : Mem :=
  let out := s.regs.get .rdx
  let words := expectedWords bytes
  (s.mem.writeSize .q out words.1).writeSize .q (out + 8) words.2

def returnAddress (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp)

structure CallInput (base : Val) (s : Cpu) (bytes : List UInt8) : Prop where
  start : ValidAt base 0 s
  targets : BranchTargets base
  fits : bytes.length < 2 ^ 64
  stagedExtent : s.mem.readSize .q (s.regs.get .rsi) = BitVec.ofNat 64 (staged bytes).length
  originalExtent : s.mem.readSize .q (s.regs.get .rsi + 8) = BitVec.ofNat 64 bytes.length
  sourceBytes : ∀ i : Fin (staged bytes).length,
    s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = (staged bytes)[i].toBitVec
  separateImage : ∀ addr, Region base image.length addr → ¬Output (s.regs.get .rdx) addr
  separateStack : ∀ addr, Region (s.regs.get .rsp) 8 addr → ¬Output (s.regs.get .rdx) addr
  retCanonical : canonical (returnAddress s) = true
  retOutside : ∀ site : Site, returnAddress s ≠ base + BitVec.ofNat 64 offsets[site.val]

private theorem write_frame (m : Mem) (p a v : Val) (outside : ¬Region p 8 a) :
    (m.writeSize .q p v).read a = m.read a := by
  apply VarintPut.X86_64.writeN_frame
  intro i bound
  intro eq
  exact outside ⟨i, bound, eq⟩

private theorem write_loaded (base : Val) (m : Mem) (p v : Val) (loaded : ImageLoaded base m)
    (separate : ∀ a, Region base image.length a → ¬Region p 8 a) :
    ImageLoaded base (m.writeSize .q p v) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  rw [← loaded]
  apply List.map_congr_left
  intro i member
  rw [write_frame m p _ v (separate _ ⟨i, List.mem_range.mp member, rfl⟩)]

private theorem write_stack (m : Mem) (p v stack : Val)
    (separate : ∀ addr, Region stack 8 addr → ¬Region p 8 addr) :
    (m.writeSize .q p v).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact write_frame m p _ v (separate _ ⟨i, hi, rfl⟩)

private theorem ready_stored (base : Val) (s t : Cpu) (bytes : List UInt8)
    (ready : Ready base s t (expectedWords bytes)) :
    (storeResult t .r8 0 3).mem = s.mem.writeSize .q (s.regs.get .rdx) (expectedWords bytes).1 ∧
      (storedResult t).mem = resultMemory s bytes := by
  have first : (storeResult t .r8 0 3).mem =
      s.mem.writeSize .q (s.regs.get .rdx) (expectedWords bytes).1 := by
    change t.mem.writeSize .q (t.regs.get .rdx + 0#64) (t.regs.get .r8) = _
    rw [BitVec.add_zero, ready.mem, ready.output, ready.value]
  have out : (storeResult t .r8 0 3).regs.get .rdx = t.regs.get .rdx := rfl
  have count : (storeResult t .r8 0 3).regs.get .r9 = t.regs.get .r9 := rfl
  refine ⟨first, ?_⟩
  change (storeResult t .r8 0 3).mem.writeSize .q
    ((storeResult t .r8 0 3).regs.get .rdx + 8) ((storeResult t .r8 0 3).regs.get .r9) = _
  rw [first, out, count, ready.output, ready.count]
  rfl

inductive FirstReturn (base target : Val) : Cpu → List Observation → Cpu → Prop
  | done (s : Cpu) (atReturn : s.rip = target) : FirstReturn base target s [] s
  | next {s t : Cpu} {inst : Instr} {events : List Observation}
      (before : s.rip ≠ target) (running : s.ms = none) (fetched : fetch base s = some inst)
      (rest : FirstReturn base target (step inst s) events t) :
      FirstReturn base target s (observe s inst :: events) t

theorem valid_first_return (base target : Val) (sites : List Site) (s : Cpu)
    (valid : ValidPath base sites s) (outside : ∀ site : Site, target ≠ base + BitVec.ofNat 64 offsets[site.val])
    (returned : (replay sites s).1.rip = target) :
    FirstReturn base target s (replay sites s).2 (replay sites s).1 := by
  induction sites generalizing s with
  | nil => exact .done _ returned
  | cons site tail ih =>
    obtain ⟨⟨loaded, running, pc⟩, rest⟩ := valid
    have fetched := fetch_site base s site.val site.isLt loaded pc
    have fetched' : fetch base s = some instructions[site.val] := by
      simpa only [getElem!_pos, show site.val < instructions.length from site.isLt] using fetched
    exact .next (fun eq => outside site (eq.symm.trans pc)) running fetched' (ih _ rest returned)

theorem trace_length (sites : List Site) (s : Cpu) : (replay sites s).2.length = sites.length := by
  induction sites generalizing s with
  | nil => rfl
  | cons site tail ih => simp only [replay, List.length_cons, ih]

theorem result_frame (s : Cpu) (bytes : List UInt8) (a : Val) (outside : ¬Output (s.regs.get .rdx) a) :
    (resultMemory s bytes).read a = s.mem.read a := by
  unfold resultMemory
  rw [write_frame _ _ _ _ (fun member => outside (.inr member)),
    write_frame _ _ _ _ (fun member => outside (.inl member))]

def callAccesses (s : Cpu) (bytes : List UInt8) : List Access :=
  [⟨s.regs.get .rsi + 8, 8, false⟩, ⟨s.regs.get .rsi, 8, false⟩] ++
    prefixAccesses (s.regs.get .rdi) 0 (reads 9 (staged bytes)) ++
    [⟨s.regs.get .rdx, 8, true⟩, ⟨s.regs.get .rdx + 8, 8, true⟩,
      ⟨s.regs.get .rsp, 8, false⟩]

private theorem entry_accesses (s : Cpu) (run : s.ms = none) :
    accesses (replay entrySites s).2 =
      [⟨s.regs.get .rsi + 8, 8, false⟩, ⟨s.regs.get .rsi, 8, false⟩] := by
  have first : stepAt 0 s = loadWord s .r11 8 4 := ShellSize.X86_64.mov_load _ _ _ _ _ run
  unfold entrySites
  change (eventAt 0 s).accesses ++
    (eventAt 1 (stepAt 0 s)).accesses ++ [] = _
  rw [first]
  change [Access.mk (s.regs.get .rsi + 0#64 + 8) 8 false,
    Access.mk (s.regs.get .rsi + 0#64 + 0#64) 8 false] = _
  rw [BitVec.add_zero, BitVec.add_zero]

private theorem finish_accesses (s : Cpu) (run : s.ms = none) :
    accesses (replay finishSites s).2 =
      [⟨s.regs.get .rdx, 8, true⟩, ⟨s.regs.get .rdx + 8, 8, true⟩,
        ⟨s.regs.get .rsp, 8, false⟩] := by
  simp only [finishSites, replay, site_value s run, site_count s run, site_status s run]
  change [Access.mk (s.regs.get .rdx + 0#64 + 0#64) 8 true,
    Access.mk (s.regs.get .rdx + 0#64 + 8) 8 true, Access.mk (s.regs.get .rsp) 8 false] = _
  rw [BitVec.add_zero, BitVec.add_zero]

private theorem call_loop (base : Val) (s : Cpu) (bytes : List UInt8) (call : CallInput base s bytes) :
    ∃ sites, sites = entrySites ++ loopSites 9 bytes.length (staged bytes) ∧
      ValidPath base sites s ∧ Ready base s (replay sites s).1 (expectedWords bytes) ∧
      sites.length ≤ 147 ∧
      accesses (replay sites s).2 = [⟨s.regs.get .rsi + 8, 8, false⟩, ⟨s.regs.get .rsi, 8, false⟩] ++
        prefixAccesses (s.regs.get .rdi) 0 (reads 9 (staged bytes)) := by
  let initial := loopStart s
  obtain ⟨source, out, extent, original, value, count, shift, stack, mem, run, pc⟩ := entry_fields s
  have atHead : ValidAt base 5 initial := ⟨mem ▸ call.start.1, run.trans call.start.2.1, by
    rw [pc, call.start.2.2, BitVec.add_assoc]
    rfl⟩
  have callHead : LoopInput base initial 0 bytes.length (staged bytes) := by
    refine ⟨atHead, count, shift, ?_, original.trans call.originalExtent, call.fits, ?_, ?_, ?_⟩
    · rw [Nat.zero_add]
      exact extent.trans call.stagedExtent
    · rw [Nat.zero_add, staged_length]
      exact Nat.min_le_right ..
    · rw [Nat.zero_add, staged_length]
      exact Nat.min_le_left ..
    · intro i
      rw [mem, source, Nat.zero_add]
      exact call.sourceBytes i
  obtain ⟨loop, loopShape, loopPath, ready, bound, trace⟩ := execute_loop base 9 0 bytes.length
    (staged bytes) initial rfl callHead call.targets
  have result : stagedLoop 9 0 (initial.regs.get .r8) (bytes.length - 0) (staged bytes) =
      expectedWords bytes := by rw [value, Nat.sub_zero, staged_reference]; rfl
  have transfer := entry_replay s call.start.2.1
  have adapted : Ready base s (replay loop (replay entrySites s).1).1 (expectedWords bytes) := by
    rw [transfer, ← result]
    exact ready.start mem out stack
  have nextPath : ValidPath base loop (replay entrySites s).1 := by
    rw [transfer]
    exact loopPath
  obtain ⟨path, after⟩ := append_ready (entry_valid base s call.start) nextPath adapted
  refine ⟨entrySites ++ loop, by rw [loopShape], path, after, ?_, ?_⟩
  · rw [List.length_append]
    change 5 + loop.length ≤ 147
    omega
  · rw [accesses_append, transfer, entry_accesses s call.start.2.1, trace, source]

def callSites (bytes : List UInt8) : List Site :=
  (entrySites ++ loopSites 9 bytes.length (staged bytes)) ++ finishSites

theorem execute_call (base : Val) (s : Cpu) (bytes : List UInt8) (call : CallInput base s bytes) :
    ∃ sites, let final := (replay sites s).1
      sites = callSites bytes ∧ ValidPath base sites s ∧ final.rip = returnAddress s ∧ final.ms = none ∧
      final.regs.get .rax = 0 ∧ final.regs.get .rsp = s.regs.get .rsp + 8 ∧
      final.mem = resultMemory s bytes ∧ sites.length ≤ 151 ∧
      accesses (replay sites s).2 = callAccesses s bytes := by
  obtain ⟨before, shape, path, ready, bound, trace⟩ := call_loop base s bytes call
  let t := (replay before s).1
  obtain ⟨first, both⟩ := ready_stored base s t bytes ready
  have firstLoaded : ImageLoaded base (storeResult t .r8 0 3).mem := by
    rw [first]
    exact write_loaded base s.mem _ _ call.start.1 (fun a h member => call.separateImage a h (.inl member))
  have bothLoaded : ImageLoaded base (storedResult t).mem := by
    rw [both]
    exact write_loaded base _ _ _ (first ▸ firstLoaded)
      (fun a h member => call.separateImage a h (.inr member))
  have ret : (storedResult t).mem.readSize .q (t.regs.get .rsp) = returnAddress s := by
    rw [both, ready.stack]
    unfold resultMemory returnAddress
    rw [write_stack _ _ _ _ (fun a region member => call.separateStack a region (.inr member)),
      write_stack _ _ _ _ (fun a region member => call.separateStack a region (.inl member))]
  have finishPath := finish_valid base t ready.pc firstLoaded bothLoaded
  have finishEq := finish_replay t (returnAddress s) ready.pc.2.1 ret call.retCanonical
  refine ⟨before ++ finishSites, by rw [shape]; rfl, (validPath_append base before finishSites s).mpr ⟨path, finishPath⟩, ?_⟩
  have replayEq : (replay (before ++ finishSites) s).1 = terminalState t (returnAddress s) := by
    rw [replay_append]
    exact finishEq
  rw [replayEq]
  refine ⟨rfl, ready.pc.2.1, rfl, ?_, both, ?_, ?_⟩
  · change t.regs.get .rsp + 8 = _
    rw [ready.stack]
  · rw [List.length_append]
    change before.length + 4 ≤ 151
    omega
  · rw [accesses_append, trace, finish_accesses _ ready.pc.2.1, ready.output, ready.stack]
    rfl

theorem exact_call (base : Val) (s : Cpu) (bytes : List UInt8) (call : CallInput base s bytes) :
    ∃ events final,
      FirstReturn base (returnAddress s) s events final ∧ Run base s events final ∧
      final.rip = returnAddress s ∧ final.ms = none ∧ final.regs.get .rax = 0 ∧
      final.regs.get .rsp = s.regs.get .rsp + 8 ∧ final.mem = resultMemory s bytes ∧
      (∀ a, ¬Output (s.regs.get .rdx) a → final.mem.read a = s.mem.read a) ∧
      events.length ≤ 151 ∧ accesses events = callAccesses s bytes ∧
      events.map Observation.pc = (callSites bytes).map (fun site => base + BitVec.ofNat 64 offsets[site.val]) ∧
      events.map Observation.width = (callSites bytes).map (fun site => instructions[site.val].len) := by
  obtain ⟨sites, shape, valid, returned, running, status, stack, memory, length, trace⟩ := execute_call base s bytes call
  refine ⟨_, _, valid_first_return base _ sites s valid call.retOutside returned, validPath_run base sites s valid,
    returned, running, status, stack, memory, ?_, ?_, trace, ?_, ?_⟩
  · intro a outside
    rw [memory]
    exact result_frame s bytes a outside
  · rw [trace_length]
    exact length
  · rw [← shape]
    exact replay_pcs _ _ _ valid
  · rw [← shape]
    exact replay_widths _ _

#print axioms exact_call

end Libp2p.VarintGet.X86_64
