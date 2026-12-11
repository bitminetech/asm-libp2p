import Proofs.ShellSockaddrX86_64Prepare

namespace Libp2p.ShellSockaddr.X86_64
open X86
open Libp2p.VarintLength.X86_64 (ambient)
open Libp2p.ShellSize.X86_64 (zero_reg32 return_step)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000

structure Result (s f : Cpu) : Prop where
  memory : Frame s f
  returned : f.rip = s.mem.readSize .q s.regs.rsp
  status : f.regs.rax = 0
  running : f.ms = none
  stack : f.regs.rsp = s.regs.rsp + 8
  reg : ∀ r : GPR, r ∉ ([.rax, .rcx, .r8, .rsp] : List GPR) → f.regs.get r = s.regs.get r
  environment : ambient f = ambient s
  oracleBits : f.oracle.bits = s.oracle.bits

private theorem trunc_read32 (m : Mem) (p : Val) :
    Value.trunc .d (m.readSize .q p) = m.readSize .d p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have mask (j : Nat) (fit : j < 64) : (4294967295 : Val).getLsbD j = decide (j < 32) := by
    have all : ∀ k : Fin 64, (4294967295 : Val).getLsbD k.val = decide (k.val < 32) := by decide +kernel
    exact all ⟨j, fit⟩
  simp only [Value.trunc, Mem.readSize, Mem.readN, Size.bytes, Size.mask, BitVec.getLsbD_or,
    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, Nat.sub_sub]
  rw [mask i bound]
  by_cases small : i < 32
  · simp (disch := omega) [small, show i - 24 < 8 by omega, show i - 32 < 8 by omega,
      show i - 40 < 8 by omega, show i - 48 < 8 by omega, show i - 56 < 8 by omega]
  · simp (disch := omega) [small, show ¬i < 8 by omega, show ¬i - 8 < 8 by omega,
      show ¬i - 16 < 8 by omega, show ¬i - 24 < 8 by omega]

private theorem narrow_rax (s : Cpu) (m : Mem) (p : Val) :
    Value.trunc .d (s.setReg .d .rax (m.readSize .d p)).regs.rax = Value.trunc .d (m.readSize .q p) := by
  have idempotent (v : Val) : Value.trunc .d (Value.trunc .d v) = Value.trunc .d v := by
    simp [Value.trunc, BitVec.and_assoc]
  change Value.trunc .d (Value.trunc .d (m.readSize .d p)) = _
  rw [← trunc_read32 m p, idempotent, idempotent]

def copySite (v6 : Bool) : Fin 26 := if v6 then 19 else 12
def lengthSite (v6 : Bool) : Fin 26 := if v6 then 23 else 14
def zeroSite (v6 : Bool) : Fin 26 := if v6 then 24 else 15
def retSite (v6 : Bool) : Fin 26 := if v6 then 25 else 16

theorem fields {layout : Layout} {base : Val} {s t : Cpu} (v6 : Bool)
    (entry : Entry layout base s) (h : Stable s t)
    (pc : t.rip = SitePC base (if v6 then 17 else 10))
    (port : Value.trunc .w t.regs.r8 = (networkPort (addressValue s).port).setWidth 64) :
    ∃ u, Stable s u ∧ u.rip = SitePC base (copySite v6) ∧
      u.mem = (t.mem.writeSize .w s.regs.rsi ((familyPrefix layout v6).setWidth 64)).writeSize
        .w (s.regs.rsi + 2) ((networkPort (addressValue s).port).setWidth 64) ∧
      Retires layout base (traceEvents base s (List.range' (if v6 then 17 else 10) 2)) t u := by
  let i : Fin 26 := if v6 then 17 else 10
  let j : Fin 26 := if v6 then 18 else 11
  let a := ({t with mem := t.mem.writeSize .w s.regs.rsi ((familyPrefix layout v6).setWidth 64)}).setRip
    (base + BitVec.ofNat 64 (offsets[i.val] + 5))
  have word : (instructions layout)[i.val]! =
      ⟨.mov .w (toAddress 0) (.imm ((familyPrefix layout v6).setWidth 64)), 5⟩ := by
    cases v6 <;> rfl
  have first : Stable s a ∧ ObservedStep layout base t a (SiteEvent base s i) :=
    storeFamilyAt entry h i pc v6 word
  have pcA : a.rip = SitePC base j := by cases v6 <;> rfl
  let p := (networkPort (addressValue s).port).setWidth 64
  let u := ({a with mem := a.mem.writeSize .w (s.regs.rsi + 2) p}).setRip
    (base + BitVec.ofNat 64 (offsets[j.val] + 5))
  have moved : (instructions layout)[j.val]! = ⟨.mov .w (toAddress 2) (.reg .r8), 5⟩ := by
    cases v6 <;> rfl
  have second : Stable s u ∧ ObservedStep layout base a u (SiteEvent base s j) :=
    storeAt entry first.1 j pcA .w .r8 2 5 p port (by decide) moved
  have pos : u.rip = SitePC base (copySite v6) := by cases v6 <;> rfl
  refine ⟨u, second.1, pos, rfl, ?_⟩
  cases v6 <;> exact .next first.2 (.next second.2 (.done _))

theorem copyIPv4 {layout : Layout} {base : Val} {s t : Cpu} (entry : Entry layout base s)
    (h : Stable s t) (pc : t.rip = SitePC base 12) :
    ∃ u, Stable s u ∧ u.rip = SitePC base 14 ∧
      u.mem = t.mem.writeSize .d (s.regs.rsi + 4) (Value.trunc .d (addressValue s).lowIP) ∧
      Retires layout base (traceEvents base s (List.range' 12 2)) t u := by
  let a := (t.setReg .d .rax (s.mem.readSize .d (s.regs.rdi + 16))).setRip (SitePC base 13)
  have first : Stable s a ∧ ObservedStep layout base t a (SiteEvent base s 12) :=
    loadAt entry h 12 pc .d .rax 16 3 (by simp) (by decide) rfl
  let ip := Value.trunc .d (addressValue s).lowIP
  let u := ({a with mem := a.mem.writeSize .d (s.regs.rsi + 4) ip}).setRip (SitePC base 14)
  have expected : Value.trunc .d a.regs.rax = ip := narrow_rax t s.mem (s.regs.rdi + 16)
  have second : Stable s u ∧ ObservedStep layout base a u (SiteEvent base s 13) :=
    storeAt entry first.1 13 rfl .d .rax 4 3 ip expected (by decide) rfl
  exact ⟨u, second.1, rfl, rfl, .next first.2 (.next second.2 (.done _))⟩

theorem copyIPv6 {layout : Layout} {base : Val} {s t : Cpu} (entry : Entry layout base s)
    (h : Stable s t) (pc : t.rip = SitePC base 19) :
    ∃ u, Stable s u ∧ u.rip = SitePC base 23 ∧
      u.mem = (t.mem.writeSize .q (s.regs.rsi + 8) (addressValue s).lowIP).writeSize
        .q (s.regs.rsi + 16) (addressValue s).highIP ∧
      Retires layout base (traceEvents base s (List.range' 19 4)) t u := by
  let ip := addressValue s
  let a := (t.setReg .q .rax ip.lowIP).setRip (SitePC base 20)
  have first : Stable s a ∧ ObservedStep layout base t a (SiteEvent base s 19) :=
    loadAt entry h 19 pc .q .rax 16 4 (by simp) (by decide) rfl
  let b := ({a with mem := a.mem.writeSize .q (s.regs.rsi + 8) ip.lowIP}).setRip (SitePC base 21)
  have low : Value.trunc .q a.regs.rax = ip.lowIP := by
    simp [a, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
  have second : Stable s b ∧ ObservedStep layout base a b (SiteEvent base s 20) :=
    storeAt entry first.1 20 rfl .q .rax 8 4 ip.lowIP low (by decide) rfl
  let c := (b.setReg .q .rax ip.highIP).setRip (SitePC base 22)
  have third : Stable s c ∧ ObservedStep layout base b c (SiteEvent base s 21) :=
    loadAt entry second.1 21 rfl .q .rax 24 4 (by simp) (by decide) rfl
  let u := ({c with mem := c.mem.writeSize .q (s.regs.rsi + 16) ip.highIP}).setRip (SitePC base 23)
  have high : Value.trunc .q c.regs.rax = ip.highIP := by
    simp [c, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
  have fourth : Stable s u ∧ ObservedStep layout base c u (SiteEvent base s 22) :=
    storeAt entry third.1 22 rfl .q .rax 16 4 ip.highIP high (by decide) rfl
  exact ⟨u, fourth.1, rfl, rfl, .next first.2 (.next second.2 (.next third.2 (.next fourth.2 (.done _))))⟩

theorem commitAddress {layout : Layout} {base : Val} {s t : Cpu} (v6 : Bool)
    (entry : Entry layout base s) (h : Stable s t) (pc : t.rip = SitePC base (lengthSite v6)) :
    ∃ f, Result s f ∧ f.mem = t.mem.writeSize .q s.regs.rdx (nativeLength v6) ∧
      Retires layout base (traceEvents base s (List.range' (lengthSite v6).val 3)) t f := by
  let i := lengthSite v6
  let a := ({t with mem := t.mem.writeSize .q s.regs.rdx (nativeLength v6)}).setRip
    (base + BitVec.ofNat 64 (offsets[i.val] + 7))
  have lenInst : (instructions layout)[i.val]! = ⟨.mov .q toLength (.imm (nativeLength v6)), 7⟩ := by
    cases v6 <;> rfl
  have first : Stable s a ∧ ObservedStep layout base t a (SiteEvent base s i) :=
    storeLengthAt entry h i pc v6 lenInst
  have pcA : a.rip = SitePC base (zeroSite v6) := by cases v6 <;> rfl
  let b := ((a.undefBit.2.setFlags (Flags.logic .d 0 a.undefBit.1 a.flags)).setReg .d .rax 0).setRip
    (SitePC base (retSite v6))
  have hb : Stable s b := ((first.1.oracle.setFlags _).setReg _ .rax _ (by simp)).movePC _
  have second : ObservedStep layout base a b (SiteEvent base s (zeroSite v6)) := by
    have inst : (instructions layout)[(zeroSite v6).val]! = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ := by
      cases v6 <;> rfl
    apply onSite entry first.1 (zeroSite v6) pcA
    rw [inst, zero_reg32 a .rax 2 first.1.running]
    have next : a.rip + BitVec.ofNat 64 2 = SitePC base (retSite v6) := by
      cases v6
      · exact afterPC base a 58 2 pcA
      · exact afterPC base a 94 2 pcA
    rw [next]
  let f := (b.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
  have last : ObservedStep layout base b f (SiteEvent base s (retSite v6)) := by
    apply onSite entry hb (retSite v6) rfl
    have inst : (instructions layout)[(retSite v6).val]! = ⟨.ret, 1⟩ := by cases v6 <;> rfl
    have target : canonical (b.mem.readSize .q (b.regs.get .rsp)) = true :=
      (congrArg canonical (hb.returnWord entry)).trans entry.returnCanonical
    rw [inst, return_step b hb.running target]
    change (b.setReg .q .rsp (b.regs.rsp + 8)).setRip (b.mem.readSize .q b.regs.rsp) = f
    rw [hb.returnWord entry, hb.stack]
  have trace : Retires layout base (traceEvents base s (List.range' i.val 3)) t f := by
    cases v6 <;> exact .next first.2 (.next second (.next last (.done _)))
  refine ⟨f, ⟨hb.frame, rfl, ?_, hb.running, ?_, ?_, hb.environment, hb.oracleBits⟩, rfl, trace⟩
  · simp [f, b, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Value.trunc]
  · simp [f, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
  · intro r keep
    have different : GPR.rsp ≠ r := fun same => keep (by simp [← same])
    have kept : r ∉ ([.rax, .rcx, .r8] : List GPR) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at keep ⊢
      exact fun h => keep (h.elim Or.inl (fun h' => Or.inr (h'.elim Or.inl (fun h'' => Or.inr (Or.inl h'')))))
    have preserved := Cpu.getReg_setReg_ne b .q .q .rsp r (s.regs.rsp + 8) different
    have saved := hb.reg r kept
    simpa [f, Cpu.setRip, Cpu.getReg] using preserved.trans (by simpa [Cpu.getReg] using saved : b.getReg .q r = s.getReg .q r)

theorem invoke {layout : Layout} {base : Val} {s : Cpu} (entry : Entry layout base s) :
    ∃ f, Result s f ∧ f.mem = referenceMemory layout s ∧
      Retires layout base (callTrace base s) s f := by
  obtain ⟨t, stable, clear, port, pc, prep⟩ := prepare entry
  cases selected : isIPv6 s with
  | false =>
    obtain ⟨u, hu, pu, mu, tu⟩ := fields false entry stable
      (by simpa only [selected, Bool.false_eq_true, if_false] using pc) port
    obtain ⟨v, hv, pv, mv, tv⟩ := copyIPv4 entry hu pu
    obtain ⟨f, hf, mf, tf⟩ := commitAddress false entry hv pv
    refine ⟨f, hf, ?_, ?_⟩
    · have selector : ((addressValue s).family == 6) = false := selected
      simp only [referenceMemory, resultLength, selected, selector, Bool.false_eq_true, if_false, mf, mv, mu, clear]
    · have trace := ((prep.append tu).append tv).append tf
      rw [callTrace, selected]
      exact trace
  | true =>
    obtain ⟨u, hu, pu, mu, tu⟩ := fields true entry stable (by simpa only [selected, if_true] using pc) port
    obtain ⟨v, hv, pv, mv, tv⟩ := copyIPv6 entry hu pu
    obtain ⟨f, hf, mf, tf⟩ := commitAddress true entry hv pv
    refine ⟨f, hf, ?_, ?_⟩
    · have selector : ((addressValue s).family == 6) = true := selected
      simp only [referenceMemory, resultLength, selected, selector, if_true, mf, mv, mu, clear]
    · have trace := ((prep.append tu).append tv).append tf
      rw [callTrace, selected]
      exact trace

end Libp2p.ShellSockaddr.X86_64
