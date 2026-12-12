import Models.McSentX86_64Contract
import Proofs.McSentX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.McSent.X86_64
open X86
open Libp2p.PeerOther.X86_64 (load cmp branch zero)
open Libp2p.VarintLength.X86_64 (writeN_outside)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

def roll (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: tail => roll (stepEffect s i) tail

theorem roll_append (s : Cpu) (front back : List Nat) :
    roll s (front ++ back) = roll (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i front ih => exact ih _

def Located (base : Val) (s : Cpu) : List Nat → Prop
  | [] => True
  | i :: tail =>
    i < instructions.length ∧ s.rip = base + BitVec.ofNat 64 offsets[i]! ∧
    ImageLoaded base s.mem ∧ s.ms = none ∧
    (i = 24 → canonical (s.mem.readSize .q s.regs.rsp) = true) ∧
    Located base (stepEffect s i) tail

theorem Located.append {base : Val} {s : Cpu} {front back : List Nat}
    (left : Located base s front) (right : Located base (roll s front) back) :
    Located base s (front ++ back) := by
  induction front generalizing s with
  | nil => exact right
  | cons i front ih =>
    obtain ⟨bound, pc, image, run, ret, tail⟩ := left
    exact ⟨bound, pc, image, run, ret, ih tail right⟩

def actualTrace (s : Cpu) : List Nat → List Event
  | [] => []
  | site :: tail => observation s instructions[site]! :: actualTrace (stepEffect s site) tail

theorem Located.observed {base : Val} {s : Cpu} {path : List Nat} (h : Located base s path) :
    Retires base (actualTrace s path) s (roll s path) := by
  induction path generalizing s with
  | nil => exact .done _
  | cons site path ih =>
    obtain ⟨bound, pc, image, run, ret, tail⟩ := h
    have offsetsBound : site < offsets.length := bound
    have fetched := fetch_site base s site offsetsBound image (by
      simpa only [getElem!_pos offsets site offsetsBound] using pc)
    rw [getElem!_pos instructions site bound] at fetched
    simp only [actualTrace, roll, getElem!_pos instructions site bound]
    have one := ObservedStep.exec (base := base) (s := s) ⟨site, bound⟩ run fetched
    rw [instruction_effect ⟨site, bound⟩ s run ret] at one
    exact .next one (ih tail)

private theorem sub_word (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = !decide (a.toNat < b.toNat) := by
  change (!Cc.eval .b (Flags.sub .q a b f)) = _
  rw [ShellSize.X86_64.condition_below]

private theorem slotAddress (entry peer : Val) :
    entry + (peer >>> (5 : Nat)) * 8#64 + 80#64 = counterPtr entry peer := by
  rw [← counterAddress, BitVec.shiftLeft_eq_mul_twoPow]
  change entry + (peer >>> (5 : Nat)) * 8#64 + 80#64 =
    entry + 80#64 + (peer >>> (5 : Nat)) * 8#64
  rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm _ (80#64)]

private theorem shiftFromCL_value (s : Cpu) :
    shiftFromCL s = s.regs.rcx.toNat % 64 := by
  simp [shiftFromCL, Flags.shiftCount, Cpu.getReg, Regs.get, Value.trunc, Size.mask,
    Nat.and_two_pow_sub_one_eq_mod]
  rw [show 255 = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

local macro "basic" : tactic =>
  `(tactic| simp [roll, stepEffect, load, cmp, branch, zero, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, Size.mask,
    BitVec.add_assoc, BitVec.and_allOnes])

private theorem qword (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem shiftRight_reg (s : Cpu) (g : GPR) (v : Val) (n k : Nat) :
    (shiftRight s g v n k).regs = (s.setReg .q g (v >>> n)).regs := by
  unfold shiftRight
  split <;> simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem shiftLeft_reg (s : Cpu) (g : GPR) (v : Val) (n k : Nat) :
    (shiftLeft s g v n k).regs = (s.setReg .q g (v <<< n)).regs := by
  unfold shiftLeft
  split <;> simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem shiftRight_ip (s : Cpu) (g : GPR) (v : Val) (n k : Nat) :
    (shiftRight s g v n k).rip = s.rip + BitVec.ofNat 64 k := rfl
private theorem shiftLeft_ip (s : Cpu) (g : GPR) (v : Val) (n k : Nat) :
    (shiftLeft s g v n k).rip = s.rip + BitVec.ofNat 64 k := rfl

private theorem shiftRight_mem (s : Cpu) (g : GPR) (v : Val) (n k : Nat) :
    (shiftRight s g v n k).mem = s.mem := by
  unfold shiftRight
  split <;> simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem shiftLeft_mem (s : Cpu) (g : GPR) (v : Val) (n k : Nat) :
    (shiftLeft s g v n k).mem = s.mem := by
  unfold shiftLeft
  split <;> simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem shiftRight_running (s : Cpu) (g : GPR) (v : Val) (n k : Nat) :
    (shiftRight s g v n k).ms = s.ms := by
  unfold shiftRight
  split <;> simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

private theorem shiftLeft_running (s : Cpu) (g : GPR) (v : Val) (n k : Nat) :
    (shiftLeft s g v n k).ms = s.ms := by
  unfold shiftLeft
  split <;> simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

def setupPath : List Nat := [0,1,2,3,4,5,6]

private theorem setupState (s : Cpu) :
    let t := roll s setupPath
    t.regs.rsi = outAddr s ∧ t.regs.rdx = peerSlot s >>> (5 : Nat) ∧
    t.regs.r10 = limit s ∧ t.regs.rcx = bitShift (peerSlot s) ∧
    t.regs.rdi = entryAddr s ∧ t.regs.rsp = s.regs.rsp ∧
    t.mem = s.mem ∧ t.rip = s.rip + 24#64 ∧ t.ms = s.ms := by
  simp [setupPath, roll, stepEffect, load, slotOf, shiftRight_reg, shiftLeft_reg,
    shiftLeft_ip, shiftRight_ip, shiftLeft_mem, shiftRight_mem, shiftRight_running, shiftLeft_running,
    mask, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView,
    Size.mask, qword, BitVec.add_assoc, outAddr, queryAddr, entryAddr, peerSlot, limit, bitShift,
    BitVec.shiftLeft_eq']


def decidePath : List Nat := [7,8,9,10,11,12,13,14,15,16]
def decideEnd (s : Cpu) : Cpu := roll (roll s setupPath) decidePath

private theorem clamped (v : Val) (f : Flags) :
    (if Cc.eval .ae (Flags.sub .q v 3#64 f) then 3#64 else v) = clamp v := by
  rw [sub_word]
  simp [clamp, BitVec.ult]
  by_cases h : v.toNat < 3 <;> simp [h, Nat.not_lt.mp, Nat.not_le.mpr]

private theorem observed_count (word peer : BitVec 64) :
    word >>> ((bitShift peer).toNat % 64) &&& 3#64 = extractCounter word (bitShift peer) := by
  have tight : (bitShift peer).toNat < 63 := by
    have h := shift_bound peer
    simpa [BitVec.ult] using h
  simp [extractCounter, BitVec.ushiftRight_eq', Nat.mod_eq_of_lt (by omega : (bitShift peer).toNat < 64)]

private theorem decisionState {base : Val} {s : Cpu} {bytes peers : Nat} (entry : Entry base s bytes peers) :
    let u := decideEnd s
    u.rip = base + (if sends s then 59#64 else 80#64) ∧
    u.regs.rax = 0#64 ∧ u.regs.r8 = before s ∧ u.regs.rcx = bitShift (peerSlot s) ∧
    u.regs.rsi = outAddr s ∧ slotOf u = slotAddr s ∧ u.mem = s.mem ∧
    u.regs.rsp = s.regs.rsp ∧ u.ms = none := by
  unfold decideEnd
  generalize ht : roll s setupPath = t
  obtain ⟨out, index, config, shift, state, sp, mem, ip, live⟩ := ht ▸ setupState s
  have addr : slotOf t = slotAddr s := by
    unfold slotOf slotAddr
    rw [index, state]
    exact slotAddress _ _
  simp only [entry.pc] at ip
  unfold decidePath
  generalize hk : roll t [7,8,9,10,11,12,13,14,15] = k
  have stateK : k.rip = base + 57#64 ∧ k.regs.rax = 0#64 ∧
      k.regs.r8 = before s ∧ k.regs.rcx = bitShift (peerSlot s) ∧
      k.regs.rsi = outAddr s ∧ k.regs.rdi = t.regs.rdi ∧ k.regs.rdx = t.regs.rdx ∧
      k.mem = s.mem ∧ k.regs.rsp = s.regs.rsp ∧ k.ms = none ∧
      Cc.eval .ae k.flags = !decide (sends s) := by
    rw [← hk]
    have raw : s.mem.readSize .q (slotAddr s) = before s := rfl
    have decision : (extractCounter (before s) (bitShift (peerSlot s))).toNat <
        (clamp (limit s)).toNat ↔ sends s := by
      simpa [BitVec.ult, sends] using room_iff (before s) (peerSlot s) (limit s)
    have clampLe : (if 3 ≤ (limit s).toNat then 3#64 else limit s) = clamp (limit s) := by
      simp [clamp, BitVec.ult]
      by_cases h : (limit s).toNat < 3 <;> simp [h, Nat.not_le.mpr, Nat.not_lt.mp]
    simp [roll, stepEffect, load, cmp, zero, shiftFromCL_value, shiftRight_reg, shiftRight_ip,
      shiftRight_mem, shiftRight_running, mask, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.set, Value.writeView, Size.mask, qword, BitVec.add_assoc, out, mem, ip, live, sp,
      entry.running, shift, addr, raw, config, (show Value.trunc .d 0#64 = 0#64 from rfl),
      (show Value.trunc .d 3#64 = 3#64 from rfl), clampLe, observed_count, sub_word, decision,
      ← Nat.not_lt]
    simpa only [clamp, BitVec.ult, decide_eq_true_eq] using decision
  obtain ⟨pc, rax, word, bit, output, rdi, rdx, memory, stack, liveK, condition⟩ := stateK
  have skipAddr : k.rip + 2#64 + 21#64 = base + 80#64 := by
    rw [pc]
    simp [BitVec.add_assoc]
  rw [show ([7,8,9,10,11,12,13,14,15,16] : List Nat) = [7,8,9,10,11,12,13,14,15] ++ [16] by rfl,
    roll_append, hk]
  have slotK : slotOf k = slotAddr s := by
    simp only [slotOf, rdi, rdx]
    exact addr
  by_cases yes : sends s
  · simp [roll, stepEffect, branch, condition, yes, Cpu.setRip, pc, rax, word, bit, output,
      slotOf, rdi, rdx, memory, stack, liveK, slotK, addr, BitVec.add_assoc]
    simpa only [slotOf, BitVec.add_assoc] using addr
  · simp [roll, stepEffect, branch, condition, yes, skipAddr, entry.skippedCanonical,
      Cpu.setRipChecked, Cpu.setRip, pc, rax, word, bit, output,
      slotOf, rdi, rdx, memory, stack, liveK, slotK, addr, BitVec.add_assoc]
    simpa only [slotOf, BitVec.add_assoc] using addr


def storePath (s : Cpu) : List Nat :=
  (if sends s then [17,18,19,20,21] else []) ++ [22,23,24]

private theorem target_word_unchanged {base : Val} {s : Cpu} {bytes peers : Nat}
    (entry : Entry base s bytes peers) :
    (finalMemory s).readSize .q s.regs.rsp = returned s := by
  have stateApart :
      SpanApart (slotAddr s) 8 s.regs.rsp 8 := by
    intro i j
    have fit := (offset_fits entry.geometry).2
    have beforeEnd : counterOffset (peerSlot s) + i.val < bytes := by have := i.isLt; omega
    have safe := entry.stateStackSeparate ⟨counterOffset (peerSlot s) + i.val, beforeEnd⟩ j
    simpa [slotAddr, counterPtr, BitVec.ofNat_add, BitVec.add_assoc] using safe
  unfold finalMemory returned
  apply Libp2p.VarintLength.X86_64.may_readN
  intro j hj
  have outAway : ∀ i < 8, s.regs.rsp + BitVec.ofNat 64 j ≠ outAddr s + BitVec.ofNat 64 i :=
    fun i hi => (entry.stackSeparate ⟨i, hi⟩ ⟨j, hj⟩).symm
  change ((stateAfter s).writeN (outAddr s) (outValue s) 8).read
    (s.regs.rsp + BitVec.ofNat 64 j) = _
  rw [writeN_outside _ _ _ _ _ outAway]
  unfold stateAfter
  by_cases yes : sends s
  · rw [if_pos yes]
    apply writeN_outside
    exact fun i hi => (stateApart ⟨i, hi⟩ ⟨j, hj⟩).symm
  · rw [if_neg yes]

private theorem store_final {base : Val} {s : Cpu} {bytes peers : Nat}
    (entry : Entry base s bytes peers) :
    let u := roll (decideEnd s) (storePath s)
    u.mem = finalMemory s ∧ u.regs.rax = 0#64 ∧ u.rip = returned s ∧
      u.regs.rsp = s.regs.rsp + 8#64 ∧ u.ms = none := by
  generalize hu : decideEnd s = u
  obtain ⟨pc, zeroReg, word, shift, out, slot, mem, stack, live⟩ := hu ▸ decisionState entry
  have stay : (bitShift (peerSlot s)).toNat < 64 := by
    have tight := shift_bound (peerSlot s)
    simp only [BitVec.ult, decide_eq_true_eq] at tight
    change (bitShift (peerSlot s)).toNat < 63 at tight
    omega
  have unchanged := target_word_unchanged entry
  have outWord (yes : sends s) : outValue s = 1#64 := by
    exact if_pos yes
  have outZero (no : ¬sends s) : outValue s = 0#64 := by
    exact if_neg no
  have fixedWord (yes : sends s) : update (before s) (peerSlot s) (limit s) =
      before s + (1#64 <<< (bitShift (peerSlot s)).toNat) := by
    rw [update_by_add, if_pos (show allowed (before s) (peerSlot s) (limit s) from yes), BitVec.shiftLeft_eq' ]
  by_cases yes : sends s
  · have same : slotOf u = slotAddr s := slot
    simp only [slotOf] at slot
    have targetMem : finalMemory s =
        (s.mem.writeSize .q (slotAddr s) (before s + 1#64 <<< (bitShift (peerSlot s)).toNat)).writeSize
          .q (outAddr s) 1#64 := by
      simp only [finalMemory, stateAfter, if_pos yes, fixedWord yes, outWord yes]
    simp [storePath, yes, roll, stepEffect, shiftLeft_reg, shiftLeft_ip, shiftLeft_mem,
      shiftLeft_running, shiftFromCL_value, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Regs.set, Value.writeView, Value.trunc, Size.mask, qword, Nat.mod_eq_of_lt stay,
      BitVec.add_assoc, word, shift, out, slot, mem, stack, live, slotOf, ← targetMem, unchanged]
  · have targetMem : finalMemory s = s.mem.writeSize .q (outAddr s) 0#64 := by
      simp only [finalMemory, stateAfter, if_neg yes, outZero yes]
    simp [storePath, yes, roll, stepEffect, zero, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.undefBit, Regs.set, Value.writeView, Value.trunc, Size.mask,
      BitVec.add_assoc, zeroReg, out, mem, stack, live, ← targetMem, unchanged]


private theorem setupLocated {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers) :
    Located base s setupPath := by
  simp [Located, setupPath, instructions, sites, offsets, stepEffect, load, e.pc, e.loaded, e.running,
    shiftRight_ip, shiftRight_mem, shiftRight_running, shiftLeft_ip, shiftLeft_mem, shiftLeft_running,
    mask, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView,
    BitVec.add_assoc]

private theorem decideLocated {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers) :
    Located base (roll s setupPath) decidePath := by
  generalize ht : roll s setupPath = t
  obtain ⟨_, _, _, _, _, _, memory, ip, live⟩ := ht ▸ setupState s
  simp [Located, decidePath, instructions, sites, offsets, stepEffect, load, cmp, zero,
    shiftRight_ip, shiftRight_mem, shiftRight_running, mask, Cpu.setReg, Cpu.setFlags,
    Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, BitVec.add_assoc,
    memory, ip, live, e.pc, e.loaded, e.running]

private theorem image_transport {base : Val} {m n : Mem} (loaded : ImageLoaded base m)
    (same : ∀ i < image.length, n.read (base + BitVec.ofNat 64 i) = m.read (base + BitVec.ofNat 64 i)) :
    ImageLoaded base n := by
  have img : memoryImage base n = memoryImage base m := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [same i (List.mem_range.mp member)]
  unfold ImageLoaded
  rw [img]
  exact loaded

private theorem slot_separate {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers) :
    SpanApart (slotAddr s) 8 base image.length := by
  intro i j
  have fit := (offset_fits e.geometry).2
  have bound : counterOffset (peerSlot s) + i.val < bytes := by have := i.isLt; omega
  have apart := e.stateCodeSeparate ⟨counterOffset (peerSlot s) + i.val, bound⟩ j
  simpa [slotAddr, counterPtr, BitVec.ofNat_add, BitVec.add_assoc] using apart

private theorem image_after_slot {base : Val} {s : Cpu} {bytes peers : Nat}
    (e : Entry base s bytes peers) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q (slotAddr s) v) := by
  apply image_transport e.loaded
  intro j fit
  apply writeN_outside
  intro i within
  exact (slot_separate e ⟨i, within⟩ ⟨j, fit⟩).symm

private theorem image_after_out {base : Val} {s : Cpu} {bytes peers : Nat}
    (e : Entry base s bytes peers) (v : Val) {m : Mem} (imageHere : ImageLoaded base m) :
    ImageLoaded base (m.writeSize .q (outAddr s) v) := by
  apply image_transport imageHere
  intro j js
  apply writeN_outside
  intro i ins
  exact (e.codeSeparate ⟨i, ins⟩ ⟨j, js⟩).symm

private theorem storeLocated {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers) :
    Located base (decideEnd s) (storePath s) := by
  generalize hu : decideEnd s = u
  obtain ⟨ip, zeroReg, word, shift, out, slot, mem, stack, live⟩ := hu ▸ decisionState e
  have stay : (bitShift (peerSlot s)).toNat < 64 := by
    have tight := shift_bound (peerSlot s)
    simp only [BitVec.ult, decide_eq_true_eq] at tight
    change (bitShift (peerSlot s)).toNat < 63 at tight
    omega
  have unchanged := target_word_unchanged e
  have finalCanonical : canonical ((finalMemory s).readSize .q s.regs.rsp) = true := by
    rw [unchanged]
    exact e.returnCanonical
  have sameSlot : u.regs.rdi + (u.regs.rdx * 8#64 + 80#64) = slotAddr s := by
    simpa only [slotOf, BitVec.add_assoc] using slot
  by_cases yes : sends s
  · have fixedWord : update (before s) (peerSlot s) (limit s) =
        before s + (1#64 <<< (bitShift (peerSlot s)).toNat) := by
      rw [update_by_add, if_pos (show allowed _ _ _ from yes), BitVec.shiftLeft_eq']
    have stored : finalMemory s =
        (s.mem.writeSize .q (slotAddr s) (before s + 1#64 <<< (bitShift (peerSlot s)).toNat)).writeSize
          .q (outAddr s) 1#64 := by
      simp only [finalMemory, stateAfter, if_pos yes, fixedWord, show outValue s = 1#64 from if_pos yes]
    have finalImage : ImageLoaded base (finalMemory s) := by
      rw [stored]
      exact image_after_out e _ (image_after_slot e _)
    simp [Located, storePath, yes, instructions, sites, offsets, stepEffect, roll, shiftLeft_reg,
      shiftLeft_ip, shiftLeft_mem, shiftLeft_running, shiftFromCL_value, zero,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, Value.trunc,
      Size.mask, qword, Nat.mod_eq_of_lt stay, BitVec.add_assoc, ip, word, shift, out, slot, mem,
      stack, live, e.loaded, image_after_slot e, image_after_out e, ← stored, finalCanonical,
      finalImage, slotOf, sameSlot]
  · have stored : finalMemory s = s.mem.writeSize .q (outAddr s) 0#64 := by
      simp only [finalMemory, stateAfter, if_neg yes, show outValue s = 0#64 from if_neg yes]
    have finalImage : ImageLoaded base (finalMemory s) := by
      rw [stored]
      exact image_after_out e _ e.loaded
    simp [Located, storePath, yes, instructions, sites, offsets, stepEffect, roll, zero,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.set, Value.writeView, Value.trunc,
      Size.mask, qword, BitVec.add_assoc, ip, zeroReg, out, mem, stack, live, e.loaded,
      image_after_out e, ← stored, finalCanonical, finalImage]

theorem fullLocated {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers) :
    Located base s (path s) := by
  change Located base s (setupPath ++ (decidePath ++ storePath s))
  exact (setupLocated e).append ((decideLocated e).append (storeLocated e))


theorem actualTrace_append (s : Cpu) (front back : List Nat) :
    actualTrace s (front ++ back) = actualTrace s front ++ actualTrace (roll s front) back := by
  induction front generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, actualTrace, roll, ih]

private def accessAt (s : Cpu) (site : Nat) : List Access := (eventAt 0 s site).2

private theorem setupTrace (s : Cpu) :
    (actualTrace s setupPath).map Prod.snd = setupPath.map (accessAt s) := by
  simp [actualTrace, setupPath, instructions, sites, observation, accessAt, eventAt,
    stepEffect, load, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
    YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr,
    Ea.offset, Regs.get, queryAddr]

private theorem decisionTrace (s : Cpu) :
    (actualTrace (roll s setupPath) decidePath).map Prod.snd = decidePath.map (accessAt s) := by
  generalize ht : roll s setupPath = t
  obtain ⟨_, index, _, _, state, _, _, _, _⟩ := ht ▸ setupState s
  have addr : t.regs.rdi + (t.regs.rdx * 8#64 + 80#64) = slotAddr s := by
    rw [state, index, ← BitVec.add_assoc]
    exact slotAddress _ _
  simp [actualTrace, decidePath, instructions, sites, observation, accessAt, eventAt, slot,
    stepEffect, load, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
    YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess, Ea.addr,
    Ea.offset, Regs.get, Scale.toVal, addr, BitVec.add_assoc]

private theorem storeTrace {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers) :
    (actualTrace (decideEnd s) (storePath s)).map Prod.snd = (storePath s).map (accessAt s) := by
  generalize hu : decideEnd s = u
  obtain ⟨_, _, _, _, out, addr, _, stack, _⟩ := hu ▸ decisionState e
  have slotEq : u.regs.rdi + (u.regs.rdx * 8#64 + 80#64) = slotAddr s := by
    simpa only [slotOf, BitVec.add_assoc] using addr
  by_cases yes : sends s <;>
    simp [actualTrace, storePath, yes, instructions, sites, observation, accessAt, eventAt, slot,
      stepEffect, zero, shiftLeft_reg, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.undefBit, Regs.set,
      Value.writeView, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
      Ea.addr, Ea.offset, Regs.get, Scale.toVal, stack, out, slotEq, BitVec.add_assoc]

private theorem Located.tracePC {base : Val} {s : Cpu} {path : List Nat} (h : Located base s path) :
    (actualTrace s path).map Prod.fst = path.map (fun i => base + BitVec.ofNat 64 offsets[i]!) := by
  induction path generalizing s with
  | nil => rfl
  | cons site tail ih =>
    obtain ⟨_, pc, _, _, _, rest⟩ := h
    change s.rip :: (actualTrace (stepEffect s site) tail).map Prod.fst = _
    simp only [pc, List.map_cons, ih rest]

theorem fullTrace {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers) :
    actualTrace s (path s) = callTrace base s := by
  have ds : (actualTrace s (path s)).map Prod.snd = (callTrace base s).map Prod.snd := by
    change (actualTrace s (setupPath ++ (decidePath ++ storePath s))).map Prod.snd =
      ((setupPath ++ (decidePath ++ storePath s)).map (eventAt base s)).map Prod.snd
    have accessOnly : Prod.snd ∘ eventAt base s = accessAt s := rfl
    simp [actualTrace_append, List.map_append, List.map_map, accessOnly, setupTrace, decisionTrace,
      show roll (roll s setupPath) decidePath = decideEnd s from rfl, storeTrace e]
  have pcs := (fullLocated e).tracePC
  have fs : (actualTrace s (path s)).map Prod.fst = (callTrace base s).map Prod.fst := by
    simp [callTrace, List.map_map, Function.comp_def, eventAt, pcs]
  generalize actualTrace s (path s) = lhs at fs ds ⊢
  generalize callTrace base s = rhs at fs ds ⊢
  induction lhs generalizing rhs with
  | nil => cases rhs <;> simp_all
  | cons x xs ih =>
    cases rhs with
    | nil => simp at fs
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at fs ds
      exact (List.cons.injEq _ _ _ _).mpr ⟨Prod.ext fs.1 ds.1, ih ys fs.2 ds.2⟩

theorem sequential {base : Val} {s : Cpu} {bytes peers : Nat} (e : Entry base s bytes peers) :
    let t := roll s (path s)
    Retires base (callTrace base s) s t ∧ t.mem = finalMemory s ∧ t.regs.rax = 0#64 ∧
      t.rip = returned s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none := by
  dsimp only
  constructor
  · rw [← fullTrace e]
    exact (fullLocated e).observed
  · have ran : roll s (path s) = roll (decideEnd s) (storePath s) := by
      change roll s (setupPath ++ (decidePath ++ storePath s)) = _
      simp [roll_append, decideEnd]
    rw [ran]
    exact store_final e

end Libp2p.McSent.X86_64
