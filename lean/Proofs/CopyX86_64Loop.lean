import Proofs.CopyX86_64AccessBasic

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (observe)

def passWidth (wide : Bool) : Nat := if wide then 8 else 1

def passSite (wide : Bool) : Site := if wide then 32 else 40

def passSites (wide : Bool) : List Site := if wide then [32, 33] ++ wordBody else [40, 41] ++ byteBody

def passMemory (wide : Bool) (m : Mem) (source destination : Val) : Mem :=
  if wide then m.writeSize .q destination (m.readSize .q source)
  else m.write destination (m.read source)

def passesMemory (wide : Bool) : Nat → Mem → Val → Val → Mem
  | 0, m, _, _ => m
  | n + 1, m, source, destination =>
      let width := BitVec.ofNat 64 (passWidth wide)
      passesMemory wide n (passMemory wide m source destination) (source + width) (destination + width)

def PassesSeparate (wide : Bool) (base destination : Val) : Nat → Prop
  | 0 => True
  | n + 1 => Separated base destination (passWidth wide) ∧
      PassesSeparate wide base (destination + BitVec.ofNat 64 (passWidth wide)) n

set_option linter.unusedSimpArgs false in
private theorem wordAccess (s : Cpu) (live : s.ms = none) :
    (logEvents wordBody s).map Observation.access =
      [(some (s.regs.rsi, 8), none), (none, some (s.regs.rdx, 8)), quiet, quiet, quiet, quiet] := by
  have dst : (step instructions[34]! s).regs.rdx = s.regs.rdx := by
    simp [instructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set]
  have read (u : Cpu) : Observation.access (observe u instructions[34]!) =
      (some (u.regs.rsi, 8), none) := by
    rw [show instructions[34]! = ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩ from rfl]
    simp [Observation.access, observe, Ea.addr, Ea.offset, Regs.get]
  have written (u : Cpu) : Observation.access (observe u instructions[35]!) =
      (none, some (u.regs.rdx, 8)) := by
    rw [show instructions[35]! = ⟨.mov .q (.mem {base := some .rdx}) (.reg .rcx), 3⟩ from rfl]
    simp [Observation.access, observe, Ea.addr, Ea.offset, Regs.get]
  change Observation.access (observe s instructions[34]!) ::
    Observation.access (observe (step instructions[34]! s) instructions[35]!) ::
    [quiet, quiet, quiet, quiet] = _
  rw [read, written, dst]

set_option linter.unusedSimpArgs false in
private theorem byteAccess (s : Cpu) (live : s.ms = none) :
    (logEvents byteBody s).map Observation.access =
      [(some (s.regs.rsi, 1), none), (none, some (s.regs.rdx, 1)), quiet, quiet, quiet, quiet] := by
  have dst : (step instructions[42]! s).regs.rdx = s.regs.rdx := by
    simp [instructions, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set]
  have read (u : Cpu) : Observation.access (observe u instructions[42]!) =
      (some (u.regs.rsi, 1), none) := by
    rw [show instructions[42]! = ⟨.mov .b (.reg .rcx) (.mem {base := some .rsi}), 2⟩ from rfl]
    simp [Observation.access, observe, Ea.addr, Ea.offset, Regs.get]
  have written (u : Cpu) : Observation.access (observe u instructions[43]!) =
      (none, some (u.regs.rdx, 1)) := by
    rw [show instructions[43]! = ⟨.mov .b (.mem {base := some .rdx}) (.reg .rcx), 2⟩ from rfl]
    simp [Observation.access, observe, Ea.addr, Ea.offset, Regs.get]
  change Observation.access (observe s instructions[42]!) ::
    Observation.access (observe (step instructions[42]! s) instructions[43]!) ::
    [quiet, quiet, quiet, quiet] = _
  rw [read, written, dst]

theorem pass {wide : Bool} {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base (passSite wide))
    (enough : passWidth wide ≤ s.regs.r10.toNat)
    (back : canonical (sitePC base (passSite wide)) = true)
    (wordExit : canonical (sitePC base 40) = true)
    (byteExit : canonical (sitePC base 48) = true)
    (apart : Separated base s.regs.rdx (passWidth wide)) :
    ∃ t, Run base (passSites wide) s t ∧ t.rip = s.rip ∧ t.ms = none ∧
      ImageLoaded base t.mem ∧ t.mem = passMemory wide s.mem s.regs.rsi s.regs.rdx ∧
      t.regs.rsi = s.regs.rsi + BitVec.ofNat 64 (passWidth wide) ∧
      t.regs.rdx = s.regs.rdx + BitVec.ofNat 64 (passWidth wide) ∧
      t.regs.r10.toNat = s.regs.r10.toNat - passWidth wide ∧
      (logEvents (passSites wide) s).map Observation.access =
        passAccess (passWidth wide) s.regs.rsi s.regs.rdx := by
  cases wide
  case false =>
    let h := step instructions[41]! (step instructions[40]! s)
    have nonzero : s.regs.r10 ≠ 0#64 := by
      intro zero
      have bound : 1 ≤ s.regs.r10.toNat := enough
      rw [zero] at bound
      exact (by decide : ¬1 ≤ (0#64).toNat) bound
    obtain ⟨head, hpc, hregs, hmem, hlive⟩ := byteLoopHead loaded live entry byteExit
    rw [if_neg nonzero] at hpc
    have hApart : Separated base h.regs.rdx 1 := by
      rw [show h.regs = _ from hregs]
      exact apart
    have body := byteBodyFetched (s := h) (hmem ▸ loaded) hlive hpc hApart
    have loop : h.rip - 5#64 = s.rip := by
      rw [show h.rip = _ from hpc, entry]
      simp only [passSite, if_false, Bool.false_eq_true, sitePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have returnValid : canonical (h.rip - 5#64) = true := by rwa [loop, entry]
    obtain ⟨endPC, endLive, endMem, endRegs⟩ := byteBody_effect h hlive returnValid
    refine ⟨_, head.trans body, endPC.trans loop, endLive, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [endMem, hmem, hregs]
      exact retainImageByte (s.mem.read s.regs.rsi) loaded apart
    · rw [endMem, hmem, hregs]
      rfl
    · rw [endRegs, hregs]
      rfl
    · rw [endRegs, hregs]
      rfl
    · rw [endRegs, hregs]
      exact Libp2p.Copy.subtraction_nat _ 1 enough
    · have headAccess : (logEvents [40, 41] s).map Observation.access = [quiet, quiet] := rfl
      change (logEvents ([40, 41] ++ byteBody) s).map Observation.access = _
      rw [Run.logAppend head, List.map_append, headAccess, byteAccess h hlive, hregs]
      rfl
  case true =>
    let h := step instructions[33]! (step instructions[32]! s)
    have notSmall : ¬s.regs.r10.toNat < 8 := Nat.not_lt_of_ge enough
    obtain ⟨head, hpc, hregs, hmem, hlive⟩ := wordLoopHead loaded live entry wordExit
    rw [if_neg notSmall] at hpc
    have hApart : Separated base h.regs.rdx 8 := by
      rw [show h.regs = _ from hregs]
      exact apart
    have body := wordBodyFetched (s := h) (hmem ▸ loaded) hlive hpc hApart
    have loop : h.rip - 6#64 = s.rip := by
      rw [show h.rip = _ from hpc, entry]
      simp only [passSite, if_true, sitePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have returnValid : canonical (h.rip - 6#64) = true := by rwa [loop, entry]
    obtain ⟨endPC, endLive, endMem, endRegs⟩ := wordBody_effect h hlive returnValid
    refine ⟨_, head.trans body, endPC.trans loop, endLive, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [endMem, hmem, hregs]
      exact retainImageWord (s.mem.readSize .q s.regs.rsi) loaded apart
    · rw [endMem, hmem, hregs]
      rfl
    · rw [endRegs, hregs]
      rfl
    · rw [endRegs, hregs]
      rfl
    · rw [endRegs, hregs]
      exact Libp2p.Copy.subtraction_nat _ 8 enough
    · have headAccess : (logEvents [32, 33] s).map Observation.access = [quiet, quiet] := rfl
      change (logEvents ([32, 33] ++ wordBody) s).map Observation.access = _
      rw [Run.logAppend head, List.map_append, headAccess, wordAccess h hlive, hregs]
      rfl

theorem runPasses {wide : Bool} {base : Val} {s : Cpu} (n : Nat)
    (loaded : ImageLoaded base s.mem) (live : s.ms = none)
    (entry : s.rip = sitePC base (passSite wide))
    (enough : passWidth wide * n ≤ s.regs.r10.toNat)
    (back : canonical (sitePC base (passSite wide)) = true)
    (wordExit : canonical (sitePC base 40) = true)
    (byteExit : canonical (sitePC base 48) = true)
    (apart : PassesSeparate wide base s.regs.rdx n) :
    ∃ t, Run base (List.flatten (List.replicate n (passSites wide))) s t ∧
      t.rip = sitePC base (passSite wide) ∧ t.ms = none ∧ ImageLoaded base t.mem ∧
      t.mem = passesMemory wide n s.mem s.regs.rsi s.regs.rdx ∧
      t.regs.rsi = s.regs.rsi + BitVec.ofNat 64 (passWidth wide * n) ∧
      t.regs.rdx = s.regs.rdx + BitVec.ofNat 64 (passWidth wide * n) ∧
      t.regs.r10.toNat = s.regs.r10.toNat - passWidth wide * n ∧
      (logEvents (List.flatten (List.replicate n (passSites wide))) s).map Observation.access =
        passesAccess (passWidth wide) n s.regs.rsi s.regs.rdx := by
  induction n generalizing s with
  | zero => exact ⟨s, .refl _, entry, live, loaded, rfl, by simp, by simp, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨stepApart, restApart⟩ := apart
    have more : passWidth wide ≤ s.regs.r10.toNat := by
      rw [Nat.mul_succ] at enough
      omega
    obtain ⟨u, first, pc, running, image, mem, src, dst, count, firstAccess⟩ :=
      pass loaded live entry more back wordExit byteExit stepApart
    have left : passWidth wide * n ≤ u.regs.r10.toNat := by
      rw [count]
      rw [Nat.mul_succ] at enough
      omega
    have grants : PassesSeparate wide base u.regs.rdx n := by rwa [dst]
    obtain ⟨t, rest, tpc, tlive, timage, tmem, tsrc, tdst, tcount, restAccess⟩ :=
      ih image running (pc.trans entry) left grants
    refine ⟨t, first.trans rest, tpc, tlive, timage, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tmem, mem, src, dst]
      rfl
    · rw [tsrc, src, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (passWidth wide), Nat.mul_succ]
    · rw [tdst, dst, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm (passWidth wide), Nat.mul_succ]
    · rw [tcount, count, Nat.mul_succ]
      omega
    · rw [List.replicate_succ, List.flatten_cons, first.logAppend, List.map_append, firstAccess,
        restAccess, src, dst]
      rfl

def payloadMemory (m : Mem) (source destination : Val) (count : Nat) : Mem :=
  let words := count / 8
  let offset := BitVec.ofNat 64 (8 * words)
  passesMemory false (count % 8) (passesMemory true words m source destination)
    (source + offset) (destination + offset)

def payloadSites (count : Nat) : List Site :=
  (List.replicate (count / 8) (passSites true)).flatten ++ [32, 33] ++
    (List.replicate (count % 8) (passSites false)).flatten ++ [40, 41]

theorem runPayload {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (live : s.ms = none) (entry : s.rip = sitePC base 32)
    (wordBack : canonical (sitePC base 32) = true)
    (wordExit : canonical (sitePC base 40) = true)
    (byteExit : canonical (sitePC base 48) = true)
    (wordApart : PassesSeparate true base s.regs.rdx (s.regs.r10.toNat / 8))
    (byteApart : PassesSeparate false base
      (s.regs.rdx + BitVec.ofNat 64 (8 * (s.regs.r10.toNat / 8))) (s.regs.r10.toNat % 8)) :
    ∃ t, Run base (payloadSites s.regs.r10.toNat) s t ∧ t.rip = sitePC base 48 ∧
      t.ms = none ∧ ImageLoaded base t.mem ∧
      t.mem = payloadMemory s.mem s.regs.rsi s.regs.rdx s.regs.r10.toNat ∧
      (logEvents (payloadSites s.regs.r10.toNat) s).map Observation.access =
        payloadAccess s.regs.rsi s.regs.rdx s.regs.r10 := by
  let n := s.regs.r10.toNat
  have split : 8 * (n / 8) + n % 8 = n := by omega
  have enough : (passWidth true) * (n / 8) ≤ n := by
    change 8 * (n / 8) ≤ n
    omega
  obtain ⟨a, runWords, apc, alive, aimage, amem, asrc, adst, acount, wideAccess⟩ :=
    runPasses (wide := true) (n / 8) loaded live entry enough wordBack wordExit byteExit wordApart
  have remaining : a.regs.r10.toNat = n % 8 := by
    rw [acount]
    change n - 8 * (n / 8) = n % 8
    omega
  have small : a.regs.r10.toNat < 8 := by
    rw [remaining]
    exact Nat.mod_lt _ (by decide)
  let b := step instructions[33]! (step instructions[32]! a)
  obtain ⟨toBytes, bpc, bregs, bmem, blive⟩ := wordLoopHead aimage alive apc wordExit
  rw [if_pos small] at bpc
  have bcount : b.regs.r10.toNat = n % 8 := congrArg (fun r : Regs => r.r10.toNat) bregs |>.trans remaining
  have enoughBytes : passWidth false * (n % 8) ≤ b.regs.r10.toNat := by
    rw [bcount]
    simp [passWidth]
  have bApart : PassesSeparate false base b.regs.rdx (n % 8) := by
    rw [show b.regs = _ from bregs, adst]
    exact byteApart
  obtain ⟨c, runBytes, cpc, clive, cimage, cmem, _, _, ccount, narrowAccess⟩ :=
    runPasses (wide := false) (n % 8) (bmem ▸ aimage) blive bpc enoughBytes wordExit wordExit byteExit bApart
  have done : c.regs.r10 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [ccount, bcount]
    simp [passWidth]
  obtain ⟨leave, tpc, _, tmem, tlive⟩ := byteLoopHead cimage clive cpc byteExit
  rw [if_pos done] at tpc
  refine ⟨_, ?_, tpc, tlive, tmem ▸ cimage, ?_, ?_⟩
  · simpa only [payloadSites, List.append_assoc] using runWords.trans (toBytes.trans (runBytes.trans leave))
  · rw [tmem, cmem, show b.regs = _ from bregs, bmem, amem, asrc, adst]
    rfl

  · unfold payloadSites payloadAccess
    simp only [List.append_assoc]
    rw [runWords.logAppend, toBytes.logAppend,
      runBytes.logAppend]
    rw [List.map_append, List.map_append, List.map_append, wideAccess, narrowAccess]
    have atSource : (step instructions[33]! (step instructions[32]! a)).regs.rsi =
        s.regs.rsi + BitVec.ofNat 64 (passWidth true * (n / 8)) :=
      (congrArg Regs.rsi bregs).trans asrc
    have atDest : (step instructions[33]! (step instructions[32]! a)).regs.rdx =
        s.regs.rdx + BitVec.ofNat 64 (passWidth true * (n / 8)) :=
      (congrArg Regs.rdx bregs).trans adst
    rw [atSource, atDest]
    rfl

end Libp2p.Copy.X86_64
