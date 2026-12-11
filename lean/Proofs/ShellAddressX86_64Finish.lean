import Proofs.ShellAddressX86_64Validate

namespace Libp2p.ShellAddress.X86_64
open X86
open ShellSockaddr (Layout AddressValue)
open ShellSockaddr.X86_64 (store rotate_port)
open ShellSize.X86_64 (mov_imm zero_reg32 trunc_quad return_step)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

structure Returned (s t : Cpu) : Prop where
  frame : Frame s t
  pc : t.rip = s.mem.readSize .q s.regs.rsp
  sp : t.regs.rsp = s.regs.rsp + 8
  running : t.ms = none
  reg : ∀ r : GPR, r ∉ ([.rax,.rcx,.r8,.r9,.rsp] : List GPR) → t.regs.get r = s.regs.get r
  environment : ambient t = ambient s
  oracleBits : t.oracle.bits = s.oracle.bits

def exit (s t : Cpu) : Cpu :=
  (t.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

theorem returned {s t : Cpu} (h : Stable s t) : Returned s (exit s t) := by
  refine ⟨h.frame, rfl, ?_, h.running, ?_, h.environment, h.oracleBits⟩
  · simp [exit, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView]
  · intro r kept
    have distinct : GPR.rsp ≠ r := fun same => kept (by simp [← same])
    have earlier : r ∉ ([.rax,.rcx,.r8,.r9] : List GPR) := by
      intro old
      apply kept
      simp only [List.mem_cons, List.not_mem_nil, or_false] at old ⊢
      rcases old with h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    have same := Cpu.getReg_setReg_ne t .q .q .rsp r (s.regs.rsp + 8) distinct
    simpa [exit, Cpu.getReg, trunc_quad] using same.trans (by simpa [Cpu.getReg, trunc_quad] using h.reg r earlier : t.getReg .q r = s.getReg .q r)

theorem returnAt {layout : Layout} {base : Val} {s t : Cpu} (e : Entry layout base s)
    (h : Stable s t) (i : Fin 35) (pc : t.rip = sitePC layout base i.val)
    (instruction : (instructions layout)[i.val]! = ⟨.ret,1⟩) : Site layout base s t (exit s t) i := by
  apply onSite e h i pc
  rw [instruction, return_step t h.running (by change canonical (t.mem.readSize .q t.regs.rsp) = true; rw [h.returnWord e]; exact e.returnCanonical)]
  change (t.setReg .q .rsp (t.regs.rsp + 8)).setRip (t.mem.readSize .q t.regs.rsp) = exit s t
  rw [h.returnWord e, h.stack]
  rfl

theorem finishFailure {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.rip = sitePC layout base 33) :
    ∃ t, Returned s t ∧ t.mem = s.mem ∧ t.regs.rax = 2 ∧ Traverses layout base s [33,34] a t := by
  let b := (a.setReg .d .rax 2).setRip (sitePC layout base 34)
  have hb : Stable s b := (h.setReg .d .rax _ (by simp)).movePC _
  have sa : Site layout base s a b 33 := by
    apply advanceAt e h 33 pc
    exact mov_imm _ _ _ _ _ h.running
  have sb : Site layout base s b (exit s b) 34 := returnAt e hb 34 rfl rfl
  refine ⟨exit s b, returned hb, mem, ?_, .cons sa (.cons sb (.nil _ _ _ _))⟩
  rfl

def rotatePort (s : Cpu) : Cpu := step ⟨.rot .rol .w (.reg .r9) (.imm8 8),5⟩ s

theorem rotateFacts (s : Cpu) (live : s.ms = none) :
    let t := rotatePort s
    t.regs = s.regs.set .r9 (Value.writeView .w s.regs.r9 (Flags.rotResult .rol .w (Value.trunc .w s.regs.r9) s.flags.cf 8)) ∧
      t.rip = s.rip + 5 ∧ t.mem = s.mem ∧ t.ms = none ∧
      ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  simp [rotatePort, step, Cpu.stopped, Op.lockIllegal, live, Cpu.getReg, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set,
    Flags.rotMasked, Flags.rotReduced, ambient]

theorem rotateStable {s a : Cpu} (h : Stable s a) : Stable s (rotatePort a) := by
  obtain ⟨regs, _, mem, running, env, bits⟩ := rotateFacts a h.running
  refine ⟨?_, running, ?_, env.trans h.environment, bits.trans h.oracleBits⟩
  · intro p outside
    rw [mem]
    exact h.frame p outside
  · intro r kept
    rw [regs]
    have same := h.reg r kept
    cases r <;> simp [Regs.set, Regs.get] at kept same ⊢ <;> first | contradiction | exact same

theorem rotateExact (w : BitVec 16) (cf : Bool) :
    Value.writeView .w (w.setWidth 64) (Flags.rotResult .rol .w (Value.trunc .w (w.setWidth 64)) cf 8) =
      portablePort w := by
  unfold portablePort
  rw [← rotate_port (w.setWidth 64) cf]
  have upper : w.setWidth 64 &&& ~~~(65535 : Val) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]
    have small := w.isLt
    change (w.toNat % 2^64 &&& 18446744073709486080) = 0
    rw [Nat.mod_eq_of_lt (by omega)]
    have zero : w.toNat &&& (65535 : Nat) = w.toNat := by
      change w.toNat &&& (2^16-1) = w.toNat
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]
    have disjoint : (65535 : Nat) &&& 18446744073709486080 = 0 := by decide
    calc
      _ = (w.toNat &&& 65535) &&& 18446744073709486080 := congrArg (· &&& 18446744073709486080) zero.symm
      _ = 0 := by rw [Nat.and_assoc, disjoint, Nat.and_zero]
  let result := Flags.rotResult .rol .w (Value.trunc .w (w.setWidth 64)) cf 8
  change ((w.setWidth 64 &&& ~~~(65535 : Val)) ||| (result &&& 65535)) =
    (((w.setWidth 64 &&& ~~~(65535 : Val)) ||| (result &&& 65535)) &&& 65535)
  rw [upper]
  simp [BitVec.and_assoc]

theorem storeAt {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (i : Fin 34)
    (pc : a.rip = sitePC layout base i.val) (off : Nat) (src : GPR)
    (fit : off + 8 ≤ 32)
    (enc : (instructions layout)[i.val]! = ⟨.mov .q (output (BitVec.ofNat 64 off)) (.reg src),
      (instructions layout)[i.val]!.len⟩) (bits : Val) (reg : a.regs.get src = bits) :
    ∃ t, Stable s t ∧ t.mem = a.mem.writeSize .q (s.regs.rdx + BitVec.ofNat 64 off) bits ∧
      t.rip = sitePC layout base (i.val+1) ∧ t.regs = a.regs ∧ Site layout base s a t ⟨i.val, by omega⟩ := by
  let b : Cpu := {a with mem := a.mem.writeSize .q (s.regs.rdx + BitVec.ofNat 64 off) bits}
  have hb : Stable s b := h.store _ _ _ (spanWithin _ _ _ _ fit)
  refine ⟨b.setRip _, hb.movePC _, rfl, rfl, rfl, advanceAt e h i pc ?_⟩
  rw (occs := .pos [1]) [enc]
  unfold output
  rw [store _ _ _ _ _ _ h.running, trunc_quad, reg]
  change ({a with mem := a.mem.writeSize .q (a.regs.rdx + BitVec.ofNat 64 off) bits}).setRip _ = _
  rw [h.output]


theorem finishSuccess {layout : Layout} {base : Val} {s a : Cpu}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (pc : a.rip = sitePC layout base 25) (adr : AddressValue)
    (family : a.regs.rax = adr.family) (port : adr.port = portablePort (value s).port)
    (low : a.regs.rcx = adr.lowIP) (high : a.regs.r8 = adr.highIP) :
    ∃ t, Returned s t ∧ t.mem = encode s.mem s.regs.rdx adr ∧ t.regs.rax = 0 ∧
      Traverses layout base s [25,26,27,28,29,30,31,32] a t := by
  let raw := (value s).port
  let b := (a.setReg .d .r9 (raw.setWidth 64)).setRip (sitePC layout base 26)
  let c := rotatePort b
  have hb : Stable s b := (h.setReg .d .r9 _ (by simp)).movePC _
  have hc : Stable s c := rotateStable hb
  obtain ⟨regs, pcC, memC, _, _, _⟩ := rotateFacts b hb.running
  have pcb : b.rip = sitePC layout base 26 := rfl
  have pcc : c.rip = sitePC layout base 27 := pcC.trans (adjacent layout base 26)
  have bPort : b.regs.r9 = raw.setWidth 64 := by
    change (a.setReg .d .r9 (raw.setWidth 64)).regs.get .r9 = _
    rw [regs_write, widened16]
  have cPort : c.regs.r9 = adr.port := by
    change (rotatePort b).regs.r9 = _
    rw [regs, port]
    change Value.writeView .w b.regs.r9 (Flags.rotResult .rol .w (Value.trunc .w b.regs.r9) b.flags.cf 8) = _
    rw [bPort]
    exact rotateExact _ _
  have cFamily : c.regs.rax = adr.family := by
    change (rotatePort b).regs.rax = _
    rw [regs]
    exact family
  have cLow : c.regs.rcx = adr.lowIP := by
    change (rotatePort b).regs.rcx = _
    rw [regs]
    exact low
  have cHigh : c.regs.r8 = adr.highIP := by
    change (rotatePort b).regs.r8 = _
    rw [regs]
    exact high
  have sa : Site layout base s a b 25 := by
    apply advanceAt e h 25 pc
    change step ⟨.movx .zero .d .w .r9 (input 2),5⟩ a =
      (a.setReg .d .r9 (raw.setWidth 64)).setRip (a.rip + 5)
    rw [loadHalf _ _ _ _ h.running, h.input, mem]
    rfl
  have sb : Site layout base s b c 26 := by
    apply onSite e hb 26 pcb
    rfl
  obtain ⟨d, hd, md, pd, dr, sd⟩ := storeAt e hc 27 pcc 0 .rax (by decide) rfl _ cFamily
  have dPort : d.regs.get .r9 = adr.port := by rw [dr]; exact cPort
  obtain ⟨f, hf, mf, pf, fr, sf⟩ := storeAt e hd 28 pd 8 .r9 (by decide) rfl _ dPort
  obtain ⟨g, hg, mg, pg, gr, sg⟩ := storeAt e hf 29 pf 16 .rcx (by decide) rfl adr.lowIP (by rw [fr, dr]; exact cLow)
  obtain ⟨k, hk, mk, pk, _, sk⟩ := storeAt e hg 30 pg 24 .r8 (by decide) rfl adr.highIP
    (by rw [gr, fr, dr]; exact cHigh)
  let j := (((k.undefBit.2.setFlags (Flags.logic .d 0 k.undefBit.1 k.flags)).setReg .d .rax 0)).setRip
    (sitePC layout base 32)
  have hj : Stable s j := (((hk.oracle).setFlags _).setReg .d .rax _ (by simp)).movePC _
  have ss : Site layout base s k j 31 := by
    apply advanceAt e hk 31 pk
    exact zero_reg32 _ _ _ hk.running
  have sj : Site layout base s j (exit s j) 32 := returnAt e hj 32 rfl rfl
  refine ⟨exit s j, returned hj, ?_, rfl,
    .cons sa (.cons sb (.cons sd (.cons sf (.cons sg (.cons sk (.cons ss (.cons sj (.nil _ _ _ _))))))))⟩
  change k.mem = _
  rw [mk, mg, mf, md, show c.mem = b.mem from memC, show b.mem = a.mem from rfl, mem]
  simp [encode]

end Libp2p.ShellAddress.X86_64
