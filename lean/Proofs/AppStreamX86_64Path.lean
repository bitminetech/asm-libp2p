import Proofs.AppStreamX86_64Filter

namespace Libp2p.AppStream.X86_64

open X86

variable [Placement] [Stream.X86_64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

def filteredSites (s : Cpu) (g : Geometry) : List Nat :=
  if live s g = 0 then [] else
    [10, 11] ++ (if wordAt s (live s g + kindField) = applicationKind then
      [12, 13] ++ (if reported (wordAt s (live s g + flagsField)) then [] else [14])
    else [14])

def filterEvent (base : Val) (s : Cpu) (g : Geometry) (i : Nat) : Access :=
  (site base i, match i with
    | 10 => [(false, s.regs.rdi + BitVec.ofNat 64 (live s g + kindField), 8)]
    | 12 => [(false, s.regs.rdi + BitVec.ofNat 64 (live s g + flagsField), 8)]
    | _ => [])

def kept (s : Cpu) :=
  (s.regs.rbx, s.regs.rbp, s.regs.r11, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15,
    s.oracle.bits, VarintLength.X86_64.ambient s)

structure Filtered (base : Val) (s mid start k : Cpu) (g : Geometry) : Prop where
  run : Retires base ((site base 9, []) :: (filteredSites s g).map (filterEvent base s g)) start k
  pc : k.rip = site base 15
  running : k.ms = none
  stack : k.regs.rsp = frame s
  output : k.regs.rdx = s.regs.rdx
  returnValue : k.regs.rax = result s g
  memory : k.mem = mid.mem
  preserves : kept k = kept mid

theorem filters {base : Val} {s mid : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    ∃ k, Filtered base s mid (testLive mid) k g := by
  obtain ⟨_, running, pc, stack, node, output, value, mem⟩ := resume e called
  let p := testLive mid
  let l := effect 9 p
  have loaded : HasImage base mid.mem := imageAgree (midAgree e called e.appFrame) e.wrapper
  have pc14 : canonical (site base 14) = true := e.codeCanonical ⟨63, by decide⟩
  have pc15 : canonical (site base 15) = true := e.codeCanonical ⟨65, by decide⟩
  have check := liveDecision pc pc15
  have liveValue : (restoreLive mid).regs.rax = BitVec.ofNat 64 (live s g) := value
  have step9 : Step base p l (site base 9, []) := by
    refine retireAt (s := p) 9 (mem.symm ▸ loaded) running pc (instructionEffect9 p running) ?_
    change (p.rip, []) = _
    rw [pc]
  by_cases absent : live s g = 0
  · have jump : l = p.setRip (site base 15) := by
      change effect 9 (testLive mid) = _
      rw [check, liveValue, absent]
      rfl
    have ref : result s g = 0#64 := by
      change BitVec.ofNat 64 (visibleOffset (live s g) (wordAt s)) = _
      rw [absent]
      simp [visibleOffset]
    refine ⟨l, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simpa only [filteredSites, absent, if_true, List.map_nil] using Retires.next step9 (.done l)
    · exact congrArg Cpu.rip jump
    · exact (congrArg Cpu.ms jump).trans running
    · exact (congrArg (fun v => v.regs.rsp) jump).trans stack
    · exact (congrArg (fun v => v.regs.rdx) jump).trans output
    · exact (congrArg (fun v => v.regs.rax) jump).trans (show (testLive mid).regs.rax = result s g by rw [value, absent, ref])
    · exact (congrArg Cpu.mem jump).trans mem
    · exact (congrArg kept jump).trans (show kept (p.setRip (site base 15)) = kept mid from rfl)
  have notZero : BitVec.ofNat 64 (live s g) ≠ 0#64 := by
    have f := (liveOffset_geometry e.valid (wordAt s) (handle s) absent).2
    change live s g + Stream.stride ≤ extent at f
    have lim := e.stateExtent
    have lt : live s g < 2^64 := by have : Stream.stride = 368 := rfl; omega
    intro zero
    have nat := congrArg BitVec.toNat zero
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at nat
    exact absent nat
  have go : l = p.setRip (site base 10) := by
    change effect 9 (testLive mid) = _
    rw [check, liveValue, if_neg notZero]
  let k := effect 10 l
  let j := effect 11 k
  have unchanged : kept l = kept mid := (congrArg kept go).trans (show kept (p.setRip (site base 10)) = kept mid from rfl)
  have lMem : l.mem = mid.mem := (congrArg Cpu.mem go).trans mem
  have lPC : l.rip = site base 10 := congrArg Cpu.rip go
  have lRunning : l.ms = none := (congrArg Cpu.ms go).trans running
  have lNode : l.regs.rdi = s.regs.rdi := (congrArg (fun v => v.regs.rdi) go).trans node
  have lValue : l.regs.rax = BitVec.ofNat 64 (live s g) := (congrArg (fun v => v.regs.rax) go).trans value
  have lOutput : l.regs.rdx = s.regs.rdx := (congrArg (fun v => v.regs.rdx) go).trans output
  have lStack : l.regs.rsp = frame s := (congrArg (fun v => v.regs.rsp) go).trans stack
  have kPC : k.rip = site base 11 := by
    change l.rip + 6#64 = _
    rw [lPC]
    simp only [site, BitVec.add_assoc]
    rfl
  have readKind : l.mem.readSize .q (l.regs.rdi + l.regs.rax + 32) = wordAt s (live s g + kindField) := by
    rw [lMem, lNode, lValue, BitVec.add_assoc, ← show BitVec.ofNat 64 (live s g + kindField) = BitVec.ofNat 64 (live s g) + 32 from BitVec.ofNat_add _ _]
    exact fieldInState e called absent (field := kindField) (by decide)
  have step10 : Step base l k (filterEvent base s g 10) := by
    refine retireAt (s := l) 10 (lMem.symm ▸ loaded) lRunning lPC (instructionEffect10 l lRunning) ?_
    change (l.rip, [(false, l.regs.rdi + l.regs.rax * 1#64 + 32#64, 8)]) = _
    rw [lPC, lNode, lValue, BitVec.mul_one, BitVec.add_assoc, ← show BitVec.ofNat 64 (live s g + kindField) = BitVec.ofNat 64 (live s g) + 32#64 from BitVec.ofNat_add _ _]
    rfl
  have step11 : Step base k j (site base 11, []) := by
    refine retireAt (s := k) 11 (lMem.symm ▸ loaded) lRunning kPC (instructionEffect11 k lRunning) ?_
    change (k.rip, []) = _
    rw [kPC]
  have decided : j = k.setRip
      (if wordAt s (live s g + kindField) = applicationKind then site base 12 else site base 14) := by
    change effect 11 (effect 10 l) = _
    rw [kindDecision kPC pc14, readKind]
  rw [decided] at step11
  have masked (q : Cpu) : kept (effect 14 q) = kept q := rfl
  have afterTest (q : Cpu) : kept (effect 12 q) = kept q := rfl
  have zero {q : Cpu} (run : q.ms = none) (img : q.mem = mid.mem) (at14 : q.rip = site base 14) :
      Step base q (effect 14 q) (site base 14, []) ∧ (effect 14 q).rip = site base 15 := by
    constructor
    · refine retireAt (s := q) 14 (img.symm ▸ loaded) run at14 (instructionEffect14 q run) ?_
      change (q.rip, []) = _
      rw [at14]
    · change q.rip + 2#64 = _
      rw [at14]
      simp only [site, BitVec.add_assoc]
      rfl
  have ref : result s g = BitVec.ofNat 64 (visibleOffset (live s g) (wordAt s)) := rfl
  by_cases kind : wordAt s (live s g + kindField) = applicationKind
  · rw [if_pos kind] at step11
    let a := k.setRip (site base 12)
    let b := effect 12 a
    have aPC : a.rip = site base 12 := rfl
    have bPC : b.rip = site base 13 := by
      change site base 12 + 9#64 = _
      simp only [site, BitVec.add_assoc]
      rfl
    have aRunning : a.ms = none := lRunning
    have aMem : a.mem = mid.mem := lMem
    have bMem : b.mem = mid.mem := lMem
    have bRunning : b.ms = none := lRunning
    have readFlags : a.mem.readSize .q (a.regs.rdi + a.regs.rax + 24) =
        wordAt s (live s g + flagsField) := by
      change l.mem.readSize .q (l.regs.rdi + l.regs.rax + 24) = _
      rw [lMem, lNode, lValue, BitVec.add_assoc, ← show BitVec.ofNat 64 (live s g + flagsField) = BitVec.ofNat 64 (live s g) + 24 from BitVec.ofNat_add _ _]
      exact fieldInState e called absent (field := flagsField) (by decide)
    have step12 : Step base a b (filterEvent base s g 12) := by
      refine retireAt (s := a) 12 (aMem.symm ▸ loaded) aRunning aPC (instructionEffect12 a aRunning) ?_
      change (site base 12, [(false, l.regs.rdi + l.regs.rax * 1#64 + 24#64, 8)]) = _
      rw [lNode, lValue, BitVec.mul_one, BitVec.add_assoc, ← show BitVec.ofNat 64 (live s g + flagsField) = BitVec.ofNat 64 (live s g) + 24#64 from BitVec.ofNat_add _ _]
      rfl
    have step13 : Step base b (effect 13 b) (site base 13, []) := by
      refine retireAt (s := b) 13 (bMem.symm ▸ loaded) bRunning bPC (instructionEffect13 b bRunning) ?_
      change (b.rip, []) = _
      rw [bPC]
    have jump := reportDecision (s := a) bPC pc15
    rw [readFlags] at jump
    rw [jump] at step13
    have savedB : kept b = kept mid := (afterTest a).trans unchanged
    by_cases flag : reported (wordAt s (live s g + flagsField)) = true
    · rw [if_pos flag] at step13
      refine ⟨b.setRip (site base 15), ?_, rfl, bRunning, lStack, lOutput, ?_, bMem, savedB⟩
      · simp only [filteredSites, absent, if_false, kind, if_true, flag]
        exact .next step9 (.next step10 (.next step11 (.next step12 (.next step13 (.done _)))))
      · rw [ref]
        simp only [visibleOffset, ne_eq, absent, not_false_eq_true, kind, flag, and_self, if_true]
        exact lValue
    · rw [if_neg flag] at step13
      let z := b.setRip (site base 14)
      obtain ⟨edge, pcZ⟩ := zero (q := z) bRunning bMem rfl
      refine ⟨effect 14 z, ?_, pcZ, bRunning, lStack, lOutput, ?_, bMem, (masked z).trans savedB⟩
      · simp only [filteredSites, absent, if_false, kind, if_true, flag]
        exact .next step9 (.next step10 (.next step11 (.next step12 (.next step13 (.next edge (.done _))))))
      · rw [ref]
        simp [visibleOffset, flag]
        rfl
  · rw [if_neg kind] at step11
    let z := k.setRip (site base 14)
    obtain ⟨edge, pcZ⟩ := zero (q := z) lRunning lMem rfl
    refine ⟨effect 14 z, ?_, pcZ, lRunning, lStack, lOutput, ?_, lMem, (masked z).trans unchanged⟩
    · simp only [filteredSites, absent, if_false, kind]
      exact .next step9 (.next step10 (.next step11 (.next edge (.done _))))
    · rw [ref]
      simp only [visibleOffset, kind, false_and, and_false, if_false]
      rfl

end Libp2p.AppStream.X86_64
