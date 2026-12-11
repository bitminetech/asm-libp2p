import Proofs.CopyX86_64Memory

namespace Libp2p.Copy.X86_64

open X86

def byteView (m : Mem) : Copy.Memory :=
  fun a => UInt8.ofBitVec (m.read (BitVec.ofNat 64 a))

def Shadow (m : Mem) (pure : Copy.Memory) : Prop :=
  ∀ a < 2^64, byteView m a = pure a

private theorem read_written_byte (m : Mem) (base value : Val) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [Libp2p.VarintPut.X86_64.writeN_frame, Mem.read_write_same]
      intro j hj same
      have bad : 0#64 = BitVec.ofNat 64 (1 + j) := by
        have shifted : base = base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]
          exact same
        rw [← BitVec.ofNat_add] at shifted
        exact (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_zero] using shifted)
      have natEq := congrArg BitVec.toNat bad
      change 0 = (1 + j) % 2 ^ 64 at natEq
      rw [Nat.mod_eq_of_lt (show 1 + j < 2 ^ 64 by omega)] at natEq
      omega
    | succ i =>
      have addr : base + BitVec.ofNat 64 (i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        ac_rfl
      unfold Mem.writeN
      rw [addr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega
private theorem readN_lane_bit (mem : Mem) :
    ∀ (size : Nat) (base : Val) (lane bit : Nat),
      lane < size → size ≤ 8 → bit < 8 →
      (mem.readN base size).getLsbD (8 * lane + bit) =
        (mem.read (base + BitVec.ofNat 64 lane)).getLsbD bit := by
  intro size
  induction size with
  | zero => intro base lane bit impossible; omega
  | succ size ih =>
    intro base lane bit inside width bitBound
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases lane with
    | zero =>
      simp [bitBound, show bit < 64 by omega]
    | succ lane =>
      have high : 8 ≤ 8 * (lane + 1) + bit := by omega
      have low : 8 * (lane + 1) + bit < 64 := by omega
      have idx : 8 * (lane + 1) + bit - 8 = 8 * lane + bit := by omega
      have firstByte : (mem.read base).getLsbD (8 * (lane + 1) + bit) = false :=
        BitVec.getLsbD_of_ge _ _ high
      simp only [low, decide_true, Bool.true_and, firstByte, Bool.and_false, Bool.or_false, idx]
      rw [ih _ _ _ (by omega) (by omega) bitBound]
      have outside : ¬ 8 * (lane + 1) + bit < 8 := by omega
      have addr : base + 1#64 + BitVec.ofNat 64 lane = base + BitVec.ofNat 64 (lane + 1) := by
        rw [BitVec.add_assoc, BitVec.ofNat_add]
        exact congrArg (base + ·) (BitVec.add_comm (1 : Val) (BitVec.ofNat 64 lane))
      simp [outside, addr]

theorem readN_byte_lane (mem : Mem) (base : Val) {size lane : Nat}
    (inside : lane < size) (width : size ≤ 8) :
    ((mem.readN base size >>> (8 * lane)).setWidth 8) =
      mem.read (base + BitVec.ofNat 64 lane) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit idx
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simpa [idx] using readN_lane_bit mem size base lane bit inside width idx

theorem copy_word_lane (mem : Mem) (source dest : Val) {lane : Nat} (inside : lane < 8) :
    ((mem.writeSize .q dest (mem.readSize .q source)).read (dest + BitVec.ofNat 64 lane)) =
      mem.read (source + BitVec.ofNat 64 lane) := by
  change (mem.writeN dest (mem.readN source 8) 8).read (dest + BitVec.ofNat 64 lane) = _
  rw [read_written_byte _ _ _ _ _ inside (by decide)]
  exact readN_byte_lane mem source inside (by decide)

theorem onePass_byteView (wide : Bool) (m : Mem) (src dst a : Nat)
    (srcBound : src + passWidth wide ≤ 2^64) (dstBound : dst + passWidth wide ≤ 2^64)
    (aBound : a < 2^64) :
    byteView (passMemory wide m (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst)) a =
      reference (byteView m) src dst (passWidth wide) a := by
  by_cases inside : Within dst (passWidth wide) a
  · rw [reference, if_pos inside]
    have ha : a = dst + (a - dst) := by unfold Within at inside; omega
    cases wide
    · have eq : a = dst := by simp [Within, passWidth] at inside; omega
      subst a
      simp [byteView, passMemory, Mem.read_write_same]
    · have i : a - dst < 8 := by simp [Within, passWidth] at inside; omega
      simp only [byteView, passMemory, if_true]
      rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 dst + BitVec.ofNat 64 (a - dst) by
        rw [← BitVec.ofNat_add, ← ha]]
      rw [copy_word_lane m _ _ i, ← BitVec.ofNat_add]
  · rw [reference, if_neg inside]
    have apart : ∀ i < passWidth wide, BitVec.ofNat 64 a ≠
        BitVec.ofNat 64 dst + BitVec.ofNat 64 i := by
      intro i hi eq
      rw [← BitVec.ofNat_add] at eq
      have same := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt aBound,
        Nat.mod_eq_of_lt (by omega : dst + i < 2^64)] at same
      apply inside
      unfold Within
      omega
    unfold byteView
    rw [passFrame wide _ _ _ _ apart]

theorem pass_shadow (wide : Bool) {m : Mem} {pure : Copy.Memory} {src dst : Nat}
    (shadow : Shadow m pure) (sourceBound : src + passWidth wide ≤ 2^64)
    (destBound : dst + passWidth wide ≤ 2^64) :
    Shadow (passMemory wide m (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst))
      (reference pure src dst (passWidth wide)) := by
  intro a bound
  rw [onePass_byteView wide _ _ _ _ sourceBound destBound bound]
  by_cases inside : Within dst (passWidth wide) a
  · simp only [reference, if_pos inside]
    apply shadow
    unfold Within at inside
    omega
  · simp only [reference, if_neg inside]
    exact shadow a bound

theorem passes_shadow (wide : Bool) (n : Nat) (m : Mem) (pure : Copy.Memory)
    (src dst index : Nat) (shadow : Shadow m pure)
    (srcRoom : src + index + n * passWidth wide ≤ 2^64)
    (dstRoom : dst + index + n * passWidth wide ≤ 2^64) :
    Shadow (passesMemory wide n m (BitVec.ofNat 64 (src + index)) (BitVec.ofNat 64 (dst + index)))
      (chunkLoop src dst index (passWidth wide) n pure) := by
  induction n generalizing index m pure with
  | zero => exact shadow
  | succ n ih =>
    have sourceFit : src + index + passWidth wide ≤ 2^64 := by
      rw [Nat.succ_mul] at srcRoom
      omega
    have destFit : dst + index + passWidth wide ≤ 2^64 := by
      rw [Nat.succ_mul] at dstRoom
      omega
    simp only [passesMemory, chunkLoop, ← BitVec.ofNat_add, Nat.add_assoc]
    apply ih (shadow := pass_shadow wide shadow sourceFit destFit)
    · rw [Nat.succ_mul] at srcRoom
      omega
    · rw [Nat.succ_mul] at dstRoom
      omega

theorem payloadMemory_exact (m : Mem) (src dst count : Nat)
    (sourceFit : src + count ≤ 2^64) (destinationFit : dst + count ≤ 2^64)
    (safe : ForwardSafe src dst count) :
    Shadow (payloadMemory m (BitVec.ofNat 64 src) (BitVec.ofNat 64 dst) count)
      (reference (byteView m) src dst count) := by
  let words := count / 8
  let remainder := count % 8
  let wordBytes := 8 * words
  have wordsFit : wordBytes ≤ count := by dsimp [wordBytes, words]; omega
  have split : wordBytes + remainder = count := by dsimp [wordBytes, words, remainder]; omega
  have initial : Shadow m (byteView m) := fun _ _ => rfl
  have copied := passes_shadow true words m (byteView m) src dst 0 initial
    (by simp [passWidth]; omega) (by simp [passWidth]; omega)
  simp only [Nat.add_zero] at copied
  have done := passes_shadow false remainder _ _ src dst wordBytes copied
    (by simp [passWidth]; omega) (by simp [passWidth]; omega)
  rw [← payloadCopy_exact true (byteView m) src dst count safe]
  have tail : count - 8 * (count / 8) = count % 8 := by omega
  simpa [payloadMemory, BitVec.ofNat_add, wordBytes, words, remainder, passWidth, payloadCopy, wideCount, tail]
    using done

def expected (s : Cpu) : Nat × Copy.Memory :=
  runJob (byteView s.mem) (readJob s).toJob s.regs.rsi.toNat s.regs.rdx.toNat

theorem outcomeReference {s : Cpu}
    (layout : Layout (readJob s).toJob s.regs.rsi.toNat s.regs.rdx.toNat) :
    (callPlan s).1 = (expected s).1 ∧ Shadow (outcomeMemory s) (expected s).2 := by
  have bridge := plan_runJob (byteView s.mem) layout
  refine ⟨congrArg Prod.fst bridge, ?_⟩
  have view := congrArg Prod.snd bridge
  change (match (callPlan s).2 with
    | none => byteView s.mem
    | some (src, dst, count) => reference (byteView s.mem) src.toNat dst.toNat count.toNat) =
      (expected s).2 at view
  rw [← view]
  cases plan : (callPlan s).2 with
  | none => simp only [outcomeMemory, plan]; exact fun _ _ => rfl
  | some range =>
    obtain ⟨src, dst, count⟩ := range
    obtain ⟨r, resolved, source, dest, length⟩ := plan_ranges layout plan
    obtain ⟨safe, _, _⟩ := resolved_bounds _ _ _ _ layout resolved
    obtain ⟨srcFit, dstFit⟩ := resolved_fit layout resolved
    rw [source, dest, length] at safe
    rw [source, length] at srcFit
    rw [dest, length] at dstFit
    unfold outcomeMemory
    rw [plan]
    simpa only [BitVec.ofNat_toNat] using
      payloadMemory_exact s.mem src.toNat dst.toNat count.toNat (by omega) (by omega) safe

theorem invokeReference {base : Val} {s : Cpu}
    (imageLoaded : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (codePC : ∀ i : Site, canonical (sitePC base i) = true)
    (canReturn : canonical (returnAddress s) = true)
    (outside : ∀ i : Site, returnAddress s ≠ sitePC base i)
    (layout : Layout (readJob s).toJob s.regs.rsi.toNat s.regs.rdx.toNat)
    (code : ∀ i < image.length, ¬Within s.regs.rdx.toNat (readJob s).stateExtent.toNat
      (base + BitVec.ofNat 64 i).toNat)
    (stack : ∀ i < 8, ¬Within s.regs.rdx.toNat (readJob s).stateExtent.toNat
      (s.regs.rsp + BitVec.ofNat 64 i).toNat) :
    ∃ t, Run base (callSites s) s t ∧ BeforeReturn base (returnAddress s) (callSites s).length s t ∧
      t.rip = returnAddress s ∧ t.regs.rax = BitVec.ofNat 64 (expected s).1 ∧
      ABIFrame s t ∧ t.ms = none ∧ Shadow t.mem (expected s).2 := by
  obtain ⟨t, run, before, endPC, status, frame, running, memory, _⟩ :=
    invoke imageLoaded live pc codePC canReturn outside
      (fun _ _ _ => payloadRightsFromLayout layout code stack)
  obtain ⟨statusEq, bytes⟩ := outcomeReference layout
  exact ⟨t, run, before, endPC, status.trans (congrArg (BitVec.ofNat 64) statusEq),
    frame, running, memory.symm ▸ bytes⟩

end Libp2p.Copy.X86_64
