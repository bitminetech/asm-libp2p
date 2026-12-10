import Proofs.VarintGetX86_64Payload
import Proofs.VarintGetX86_64Tenth

namespace Libp2p.VarintGet.X86_64

open X86

structure LoopInput (base : Val) (s : Cpu) (index original : Nat) (bytes : List UInt8) : Prop where
  head : ValidAt base 5 s
  count : s.regs.get .r9 = BitVec.ofNat 64 index
  shift : s.regs.get .rcx = BitVec.ofNat 64 (7 * index)
  extent : s.regs.get .rsi = BitVec.ofNat 64 (index + bytes.length)
  originalWord : s.regs.get .r11 = BitVec.ofNat 64 original
  fits : original < 2 ^ 64
  logical : index + bytes.length ≤ original
  staged : index + bytes.length ≤ 10
  readable : ∀ i : Fin bytes.length,
    s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 (index + i.val)) = bytes[i].toBitVec

structure BranchTargets (base : Val) : Prop where
  loop : canonical (base + 15) = true
  tenth : canonical (base + 60) = true
  malformed : canonical (base + 87) = true
  truncate : canonical (base + 99) = true
  finish : canonical (base + 105) = true

structure Ready (base : Val) (s t : Cpu) (words : OutputWords) : Prop where
  pc : ValidAt base 31 t
  value : t.regs.get .r8 = words.1
  count : t.regs.get .r9 = words.2
  mem : t.mem = s.mem
  output : t.regs.get .rdx = s.regs.get .rdx
  stack : t.regs.get .rsp = s.regs.get .rsp

theorem Ready.start {base : Val} {s t u : Cpu} {words : OutputWords} (ready : Ready base t u words)
    (mem : t.mem = s.mem) (output : t.regs.get .rdx = s.regs.get .rdx)
    (stack : t.regs.get .rsp = s.regs.get .rsp) : Ready base s u words :=
  ⟨ready.pc, ready.value, ready.count, ready.mem.trans mem, ready.output.trans output,
    ready.stack.trans stack⟩

theorem Ready.retarget {base : Val} {s t : Cpu} {words : OutputWords}
    (loaded : ImageLoaded base t.mem) (running : t.ms = none)
    (value : t.regs.get .r8 = words.1) (count : t.regs.get .r9 = words.2)
    (mem : t.mem = s.mem) (output : t.regs.get .rdx = s.regs.get .rdx)
    (stack : t.regs.get .rsp = s.regs.get .rsp) :
    Ready base s (t.setRip (base + 105)) words :=
  ⟨⟨loaded, running, rfl⟩, value, count, mem, output, stack⟩

theorem append_ready {base : Val} {s : Cpu} {words : OutputWords} {front tail : List Site}
    (prefixPath : ValidPath base front s)
    (tailPath : ValidPath base tail (replay front s).1)
    (result : Ready base s (replay tail (replay front s).1).1 words) :
    ValidPath base (front ++ tail) s ∧ Ready base s (replay (front ++ tail) s).1 words := by
  refine ⟨(validPath_append base front tail s).mpr ⟨prefixPath, tailPath⟩, ?_⟩
  rw [replay_append]
  exact result

private theorem toNatInside {n : Nat} (fits : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

private theorem incrementWord (n : Nat) :
    BitVec.ofNat 64 n + 1 = BitVec.ofNat 64 (n + 1) := by
  change BitVec.ofNat 64 n + BitVec.ofNat 64 1 = _
  exact (BitVec.ofNat_add n 1).symm

theorem exhausted_path (base : Val) (s : Cpu) (index original : Nat)
    (call : LoopInput base s index original []) (targets : BranchTargets base) :
    ValidPath base (headSites ++ truncateSites) s ∧
      Ready base s (replay (headSites ++ truncateSites) s).1 (0, 0) := by
  let t := (replay headSites s).1
  have exhausted : (s.regs.get .rsi).toNat ≤ (s.regs.get .r9).toNat := by
    rw [call.extent, call.count, List.length_nil, Nat.add_zero]
    exact Nat.le_refl _
  obtain ⟨mem, regs, running, pc⟩ := head_replay base s call.head targets.truncate
  have valid : ValidAt base 29 t := ⟨mem ▸ call.head.1, running, pc.trans (if_pos exhausted)⟩
  obtain ⟨path, state, done⟩ := truncate_replay base t valid
  apply append_ready (head_valid base s call.head) path
  rw [state]
  refine ⟨done, rfl, rfl, mem, ?_, ?_⟩
  · change t.regs.get .rdx = s.regs.get .rdx
    exact congrArg (fun r : Regs => r.get .rdx) regs
  · change t.regs.get .rsp = s.regs.get .rsp
    exact congrArg (fun r : Regs => r.get .rsp) regs

def byteSites : List Site := headSites ++ readSites

structure ByteRead (base : Val) (s t : Cpu) (index : Nat) (byte : UInt8) : Prop where
  pc : ValidAt base (if index = 9 then 19 else 11) t
  source : t.regs.get .rdi = s.regs.get .rdi
  output : t.regs.get .rdx = s.regs.get .rdx
  stack : t.regs.get .rsp = s.regs.get .rsp
  extent : t.regs.get .rsi = s.regs.get .rsi
  original : t.regs.get .r11 = s.regs.get .r11
  shift : t.regs.get .rcx = s.regs.get .rcx
  count : t.regs.get .r9 = BitVec.ofNat 64 (index + 1)
  value : t.regs.get .r8 = s.regs.get .r8
  fetchedByte : t.regs.get .r10 = byte.toBitVec.zeroExtend 64
  mem : t.mem = s.mem

theorem read_loop_byte (base : Val) (s : Cpu) (index original : Nat) (byte : UInt8) (rest : List UInt8)
    (call : LoopInput base s index original (byte :: rest)) (targets : BranchTargets base) :
    ValidPath base byteSites s ∧ ByteRead base s (replay byteSites s).1 index byte := by
  let t := (replay headSites s).1
  have byteBound : index + (byte :: rest).length ≤ 10 := call.staged
  have ifRoom : ¬(s.regs.get .rsi).toNat ≤ (s.regs.get .r9).toNat := by
    rw [call.extent, call.count, toNatInside (by omega), toNatInside (by omega)]
    simp
  obtain ⟨tm, tr, running, pc⟩ := head_replay base s call.head targets.truncate
  have ready : ValidAt base 7 t := ⟨tm ▸ call.head.1, running, pc.trans (if_neg ifRoom)⟩
  have nextCount : t.regs.get .r9 + 1 = BitVec.ofNat 64 (index + 1) := by
    rw [show t.regs.get .r9 = s.regs.get .r9 from congrArg (fun r : Regs => r.get .r9) tr,
      call.count, incrementWord]
  have tenth : (t.regs.get .r9 + 1 = 10) ↔ index = 9 := by
    rw [nextCount]
    constructor
    · intro same
      have number := congrArg BitVec.toNat same
      rw [toNatInside (by simp at byteBound; omega)] at number
      change index + 1 = 10 at number
      omega
    · intro same
      rw [same]
      rfl
  have fetched : loadedByte t = byte.toBitVec.zeroExtend 64 := by
    rw [loaded_byte, tm, tr, call.count]
    exact congrArg (fun b : BitVec 8 => b.zeroExtend 64) (call.readable ⟨0, by simp⟩)
  have replayRead := read_replay base t ready targets.tenth
  let target := if t.regs.get .r9 + 1 = 10 then base + 60 else base + 34
  obtain ⟨b, count, value, origin, shift, extent, source, output, stack, mem, run, nextPC⟩ :=
    read_fields t target
  refine ⟨(validPath_append base headSites readSites s).mpr
    ⟨head_valid base s call.head, read_valid base t ready⟩, ?_⟩
  rw [byteSites, replay_append]
  change ByteRead base s (replay readSites t).1 index byte
  rw [replayRead]
  refine ⟨⟨mem ▸ ready.1, run.trans running, ?_⟩,
    source.trans (congrArg (fun r : Regs => r.get .rdi) tr),
    output.trans (congrArg (fun r : Regs => r.get .rdx) tr),
    stack.trans (congrArg (fun r : Regs => r.get .rsp) tr),
    extent.trans (congrArg (fun r : Regs => r.get .rsi) tr),
    origin.trans (congrArg (fun r : Regs => r.get .r11) tr),
    shift.trans (congrArg (fun r : Regs => r.get .rcx) tr),
    count.trans nextCount, value.trans (congrArg (fun r : Regs => r.get .r8) tr),
    b.trans fetched, mem.trans tm⟩
  change (comparedIndex t |>.setRip target).rip = _
  rw [nextPC]
  unfold target
  by_cases atTenth : index = 9
  · rw [if_pos (tenth.mpr atTenth), if_pos atTenth]
    rfl
  · rw [if_neg (fun eq => atTenth (tenth.mp eq)), if_neg atTenth]
    rfl

theorem byte_accesses (base : Val) (s : Cpu) (index original : Nat)
    (byte : UInt8) (rest : List UInt8) (call : LoopInput base s index original (byte :: rest))
    (targets : BranchTargets base) :
    accesses (replay byteSites s).2 = prefixAccesses (s.regs.get .rdi) index 1 := by
  obtain ⟨_, regs, _, _⟩ := head_replay base s call.head targets.truncate
  rw [byteSites, accesses_append, quiet_replay headSites s (by decide +kernel), List.nil_append,
    read_accesses, regs, call.count]
  rfl

private theorem eighth_eq (b a : UInt8) : b.toBitVec = a.toBitVec ↔ b = a := by
  constructor
  · exact fun eq => congrArg UInt8.ofBitVec eq
  · exact congrArg UInt8.toBitVec

def tenthPath (original : Nat) (byte : UInt8) : List Site :=
  byteSites ++ tenthSites byte.toBitVec ++
    if byte = 0 then [] else
    if (byte = 128 ∨ byte = 129) ∧ original - 9 = 1 then truncateSites else malformedSites

def loopSites : Nat → Nat → List UInt8 → List Site
  | _, _, [] => headSites ++ truncateSites
  | 0, original, byte :: _ => tenthPath original byte
  | n + 1, original, byte :: rest =>
    if byte.toNat < 128 then (byteSites ++ (payloadSites ++ [18]))
    else (byteSites ++ payloadSites) ++ loopSites n original rest

theorem tenth_result (base : Val) (s : Cpu) (original : Nat) (byte : UInt8)
    (rest : List UInt8) (call : LoopInput base s 9 original (byte :: rest))
    (targets : BranchTargets base) :
    ∃ sites, sites = tenthPath original byte ∧ ValidPath base sites s ∧ Ready base s (replay sites s).1
      (stagedLoop 0 9 (s.regs.get .r8) (original - 9) (byte :: rest)) ∧
      sites.length ≤ 16 ∧
      accesses (replay sites s).2 = prefixAccesses (s.regs.get .rdi) 9 1 := by
  obtain ⟨first, read⟩ := read_loop_byte base s 9 original byte rest call targets
  let t := (replay byteSites s).1
  let tail := tenthSites byte.toBitVec
  let u := (replay tail t).1
  obtain ⟨path, npc, mem, running, value, count, out, stack⟩ := tenth_replay base t read.pc
    byte.toBitVec read.fetchedByte targets.finish targets.truncate targets.malformed
  have nextImage : ImageLoaded base u.mem := (mem.trans read.mem) ▸ call.head.1
  have originalEq : t.regs.get .r11 = 10 ↔ original - 9 = 1 := by
    rw [read.original, call.originalWord]
    constructor
    · intro eq
      have n := congrArg BitVec.toNat eq
      rw [toNatInside call.fits] at n
      change original = 10 at n
      omega
    · intro eq
      have bound := call.logical
      have exactLen : original = 10 := by omega
      rw [exactLen]
      rfl
  have pre := (validPath_append base byteSites tail s).mpr ⟨first, path⟩
  have joined : (replay (byteSites ++ tail) s).1 = u := by rw [replay_append]
  have quiet : tail.all quietSite = true := by
    unfold tail tenthSites
    split
    · decide +kernel
    · split <;> decide +kernel
  have maxTail : tail.length ≤ 7 := by
    unfold tail tenthSites
    split
    · decide +kernel
    · split <;> decide +kernel
  have trace : accesses (replay (byteSites ++ tail) s).2 = prefixAccesses (s.regs.get .rdi) 9 1 := by
    rw [accesses_append, byte_accesses base s 9 original byte rest call targets,
      quiet_replay tail _ quiet, List.append_nil]
  have baseLength : byteSites.length = 6 := rfl
  by_cases zero : byte = 0
  · have zeroBits : byte.toBitVec = 0#8 := (eighth_eq byte 0).mpr zero
    have done : ValidAt base 31 u := ⟨nextImage, running, by
      simpa only [tenthBranch, if_pos (show byte.toBitVec = (0 : BitVec 8) from zeroBits)] using npc⟩
    refine ⟨byteSites ++ tail, by simp [tenthPath, tail, zero], pre, ?_, ?_, trace⟩
    · rw [joined]
      simp only [stagedLoop, zero, if_pos]
      exact ⟨done, value.trans read.value, count.trans read.count, mem.trans read.mem,
        out.trans read.output, stack.trans read.stack⟩
    · simp only [List.length_append, baseLength]
      omega
  · have nonzero : byte.toBitVec ≠ 0#8 := fun eq => zero ((eighth_eq byte 0).mp eq)
    have twoBits : (byte.toBitVec = (128 : BitVec 8) ∨ byte.toBitVec = (129 : BitVec 8)) ↔ byte = 128 ∨ byte = 129 :=
      or_congr (eighth_eq byte 128) (eighth_eq byte 129)
    by_cases truncate : (byte = 128 ∨ byte = 129) ∧ original - 9 = 1
    · have mark : (byte.toBitVec = (128 : BitVec 8) ∨ byte.toBitVec = (129 : BitVec 8)) ∧ t.regs.get .r11 = 10 :=
        ⟨twoBits.mpr truncate.1, originalEq.mpr truncate.2⟩
      have atTruncate : ValidAt base 29 u := ⟨nextImage, running, by
        simpa only [tenthBranch, if_neg (show byte.toBitVec ≠ (0 : BitVec 8) from nonzero), if_pos mark] using npc⟩
      obtain ⟨terminalPath, terminalReplay, done⟩ := truncate_replay base u atTruncate
      have nextPath : ValidPath base truncateSites (replay (byteSites ++ tail) s).1 := by
        rw [joined]
        exact terminalPath
      have finish : Ready base s (replay truncateSites (replay (byteSites ++ tail) s).1).1
          (stagedLoop 0 9 (s.regs.get .r8) (original - 9) (byte :: rest)) := by
        rw [joined, terminalReplay]
        simp only [stagedLoop, zero, if_false, truncate]
        refine ⟨done, rfl, rfl, mem.trans read.mem, ?_, ?_⟩
        · change u.regs.get .rdx = _
          exact out.trans read.output
        · change u.regs.get .rsp = _
          exact stack.trans read.stack
      obtain ⟨allPath, result⟩ := append_ready pre nextPath finish
      refine ⟨_, by simp [tenthPath, tail, zero, truncate, List.append_assoc], allPath, result, ?_, ?_⟩
      · have length : truncateSites.length = 2 := rfl
        simp only [List.length_append, baseLength, length]
        omega
      · rw [accesses_append, trace, quiet_replay truncateSites _ (by decide +kernel), List.append_nil]
    · have mark : ¬((byte.toBitVec = (128 : BitVec 8) ∨ byte.toBitVec = (129 : BitVec 8)) ∧ t.regs.get .r11 = 10) :=
        fun h => truncate ⟨twoBits.mp h.1, originalEq.mp h.2⟩
      have atMalformed : ValidAt base 26 u := ⟨nextImage, running, by
        simpa only [tenthBranch, if_neg (show byte.toBitVec ≠ (0 : BitVec 8) from nonzero), if_neg mark] using npc⟩
      obtain ⟨terminalPath, terminalReplay, done⟩ := malformed_replay base u atMalformed targets.finish
      have nextPath : ValidPath base malformedSites (replay (byteSites ++ tail) s).1 := by
        rw [joined]
        exact terminalPath
      have finish : Ready base s (replay malformedSites (replay (byteSites ++ tail) s).1).1
          (stagedLoop 0 9 (s.regs.get .r8) (original - 9) (byte :: rest)) := by
        rw [joined, terminalReplay]
        simp only [stagedLoop, zero, if_false, truncate]
        refine ⟨done, rfl, rfl, mem.trans read.mem, ?_, ?_⟩
        · change u.regs.get .rdx = _
          exact out.trans read.output
        · change u.regs.get .rsp = _
          exact stack.trans read.stack
      obtain ⟨allPath, result⟩ := append_ready pre nextPath finish
      refine ⟨_, by simp [tenthPath, tail, zero, truncate, List.append_assoc], allPath, result, ?_, ?_⟩
      · have length : malformedSites.length = 3 := rfl
        simp only [List.length_append, baseLength, length]
        omega
      · rw [accesses_append, trace, quiet_replay malformedSites _ (by decide +kernel), List.append_nil]

private theorem next_head (base : Val) (s : Cpu) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) : ValidAt base 5 (s.setRip (base + 15)) :=
  ⟨loaded, running, rfl⟩

set_option maxHeartbeats 500000 in
theorem execute_loop (base : Val) (slots index original : Nat) (bytes : List UInt8) (s : Cpu)
    (bound : index + slots = 9) (call : LoopInput base s index original bytes)
    (targets : BranchTargets base) :
    ∃ sites, sites = loopSites slots original bytes ∧ ValidPath base sites s ∧ Ready base s (replay sites s).1
      (stagedLoop slots index (s.regs.get .r8) (original - index) bytes) ∧
      sites.length ≤ 16 + 14 * slots ∧
      accesses (replay sites s).2 = prefixAccesses (s.regs.get .rdi) index (reads slots bytes) := by
  induction slots generalizing index bytes s with
  | zero =>
    have final : index = 9 := by omega
    subst index
    cases bytes with
    | nil =>
      obtain ⟨path, ready⟩ := exhausted_path base s 9 original call targets
      exact ⟨headSites ++ truncateSites, rfl, path, ready, by decide +kernel, quiet_replay _ _ (by decide +kernel)⟩
    | cons byte rest => exact tenth_result base s original byte rest call targets
  | succ slots ih =>
    cases bytes with
    | nil =>
      obtain ⟨path, ready⟩ := exhausted_path base s index original call targets
      have length : (headSites ++ truncateSites).length = 4 := rfl
      exact ⟨headSites ++ truncateSites, rfl, path, ready, by rw [length]; omega, quiet_replay _ _ (by decide +kernel)⟩
    | cons byte rest =>
      have fit : index < 9 := by omega
      obtain ⟨front, read⟩ := read_loop_byte base s index original byte rest call targets
      let t := (replay byteSites s).1
      have valid : ValidAt base 11 t := by
        have pc := read.pc
        rw [if_neg (by omega : index ≠ 9)] at pc
        exact pc
      let payload := if byte.toNat < 128 then payloadSites ++ [18] else payloadSites
      obtain ⟨payloadPath, effect⟩ := payload_replay base t valid byte read.fetchedByte targets.loop targets.finish
      obtain ⟨value, shift, count, extent, origin, source, out, stack, mem, running⟩ :=
        payload_fields t byte index fit read.fetchedByte (read.shift.trans call.shift)
      generalize payloadState t = p at value shift count extent origin source out stack mem running effect
      have loaded : ImageLoaded base p.mem := (mem.trans read.mem) ▸ call.head.1
      have run : p.ms = none := running.trans valid.2.1
      have path := (validPath_append base byteSites payload s).mpr ⟨front, payloadPath⟩
      have replay_eq : (replay (byteSites ++ payload) s).1 =
          p.setRip (if byte.toNat < 128 then base + 105 else base + 15) := by
        rw [replay_append]
        exact effect
      have quiet : payload.all quietSite = true := by
        unfold payload
        split <;> decide +kernel
      have length : (byteSites ++ payload).length ≤ 14 := by
        unfold payload
        split <;> decide +kernel
      have trace : accesses (replay (byteSites ++ payload) s).2 =
          prefixAccesses (s.regs.get .rdi) index 1 := by
        rw [accesses_append, byte_accesses base s index original byte rest call targets,
          quiet_replay payload _ quiet, List.append_nil]
      have value' : p.regs.get .r8 = addGroup byte index (s.regs.get .r8) :=
        value.trans (congrArg (addGroup byte index) read.value)
      by_cases done : byte.toNat < 128
      · refine ⟨byteSites ++ payload, by simp [loopSites, payload, done], path, ?_, by omega, ?_⟩
        · rw [replay_eq, if_pos done]
          simp only [stagedLoop, if_pos done]
          exact Ready.retarget loaded run value' (count.trans read.count)
            (mem.trans read.mem) (out.trans read.output) (stack.trans read.stack)
        · simpa only [reads, if_pos done] using trace
      · let next := p.setRip (base + 15)
        have linked : (replay (byteSites ++ payload) s).1 = next :=
          replay_eq.trans (congrArg p.setRip (if_neg done))
        have nextCall : LoopInput base next (index + 1) original rest := by
          have same : index + (byte :: rest).length = index + 1 + rest.length := by simp; omega
          refine ⟨next_head base p loaded run, count.trans read.count, shift, ?_,
            origin.trans (read.original.trans call.originalWord), call.fits, ?_, ?_, ?_⟩
          · exact (extent.trans (read.extent.trans call.extent)).trans (congrArg (BitVec.ofNat 64) same)
          · rw [← same]
            exact call.logical
          · rw [← same]
            exact call.staged
          · intro i
            have addr : index + 1 + i.val = index + (i.val + 1) := by omega
            have h := call.readable ⟨i.val + 1, by simp⟩
            change p.mem.read (p.regs.get .rdi + BitVec.ofNat 64 (index + 1 + i.val)) = _
            rw [mem, read.mem, source, read.source, addr]
            exact h
        obtain ⟨tail, tailSites, tailPath, ready, tailLen, tailTrace⟩ := ih (index + 1) rest next (by omega) nextCall
        have nextPath : ValidPath base tail (replay (byteSites ++ payload) s).1 :=
          (congrArg (ValidPath base tail) linked).mpr tailPath
        have result : Ready base s (replay tail (replay (byteSites ++ payload) s).1).1
            (stagedLoop (slots + 1) index (s.regs.get .r8) (original - index) (byte :: rest)) := by
          rw [linked]
          simp only [stagedLoop, if_neg done]
          have countDown : original - index - 1 = original - (index + 1) := by omega
          rw [countDown]
          have adapted := ready.start (mem.trans read.mem) (out.trans read.output) (stack.trans read.stack)
          change Ready base s (replay tail next).1 (stagedLoop slots (index + 1) (p.regs.get .r8)
            (original - (index + 1)) rest) at adapted
          rw [value'] at adapted
          exact adapted
        obtain ⟨whole, final⟩ := append_ready path nextPath result
        refine ⟨_, by simp [loopSites, payload, done, tailSites], whole, final, ?_, ?_⟩
        · rw [List.length_append]
          omega
        · rw [accesses_append, trace, linked, tailTrace]
          have same : next.regs.get .rdi = s.regs.get .rdi := source.trans read.source
          rw [same]
          simp only [reads, if_neg done]
          rw [Nat.add_comm 1 (reads slots rest)]
          rfl

end Libp2p.VarintGet.X86_64
