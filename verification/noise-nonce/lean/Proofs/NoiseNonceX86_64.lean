import Models.NoiseNonceX86_64
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.NoiseNonce.X86_64
open X86
open Libp2p.VarintLength.X86_64 (Observation observe ambient)

private theorem and_full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def ShiftEffect (s t : Cpu) (r : Regs) (size : Nat) : Prop :=
  t.regs = r ∧ t.rip = s.rip + BitVec.ofNat 64 size ∧ t.mem = s.mem ∧ t.ms = none

theorem copy_effect (s : Cpu) (running : s.ms = none) :
    ShiftEffect s (step copyReg s) { s.regs with rcx := s.regs.rdx } 3 := by
  simp [ShiftEffect, copyReg, step, Cpu.stopped, Op.lockIllegal, running,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setRip,
    Cpu.setReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, and_full]

theorem left_effect (s : Cpu) (running : s.ms = none) :
    ShiftEffect s (step shiftLeft s) { s.regs with rcx := lowWord s.regs.rcx } 4 := by
  simp [ShiftEffect, shiftLeft, lowWord, step, Cpu.stopped, Op.lockIllegal, running,
    Cpu.readOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask, and_full, Flags.shiftCount,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]

theorem right_effect (s : Cpu) (running : s.ms = none) :
    ShiftEffect s (step shiftRight s) { s.regs with rdx := highWord s.regs.rdx } 4 := by
  simp [ShiftEffect, shiftRight, highWord, step, Cpu.stopped, Op.lockIllegal, running,
    Cpu.readOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask, and_full, Flags.shiftCount,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]

theorem storeLow_state (s : Cpu) (running : s.ms = none) :
    step storeLow s =
      { s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rcx, rip := s.rip + 3 } := by
  simp [storeLow, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr,
    Ea.offset, Value.trunc, Size.mask, and_full]

theorem storeHigh_state (s : Cpu) (running : s.ms = none) :
    step storeHigh s =
      { s with mem := s.mem.writeSize .q (s.regs.rsi + 8) s.regs.rdx, rip := s.rip + 4 } := by
  simp [storeHigh, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr,
    Ea.offset, Value.trunc, Size.mask, and_full]

theorem preserve_image_writeN {base : Val} {m : Mem} (loaded : ImageLoaded base m)
    (p v : Val) (n : Nat)
    (apart : ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ImageLoaded base (m.writeN p v n) := by
  unfold ImageLoaded memoryImage at loaded ⊢
  apply Eq.trans _ loaded
  apply List.map_congr_left
  intro i hi
  have inImage : i < image.length := by simpa using hi
  rw [VarintLength.X86_64.writeN_outside m p (base + BitVec.ofNat 64 i) v n (apart i inImage)]

theorem readApart {m : Mem} {p q v : Val}
    (apart : ∀ i < 8, ∀ j < 8, p + BitVec.ofNat 64 i ≠ q + BitVec.ofNat 64 j) :
    (m.writeSize .q q v).readSize .q p = m.readSize .q p := by
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  exact VarintLength.X86_64.writeN_outside m q _ v 8 (apart i hi)

set_option linter.unusedSimpArgs false in
theorem step_ambient (s : Cpu) (inst : Instr) (running : s.ms = none)
    (leaf : inst ∈ instructions) : ambient (step inst s) = ambient s := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp [load, copyReg, shiftLeft, storeLow, shiftRight, storeHigh, zero, ret, ambient, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.addr, Ea.offset, Regs.get, Regs.set]
  all_goals repeat' (first | split | simp_all [Cpu.halt])

theorem fetch_member {base : Val} {s : Cpu} {inst : Instr}
    (loaded : ImageLoaded base s.mem) (fetched : fetch base s = some inst) : inst ∈ instructions := by
  dsimp only [fetch] at fetched
  split at fetched
  case isTrue inside =>
    rw [loaded] at fetched
    have member : some inst ∈ offsets.map (fun i => decode (image.drop i)) :=
      List.mem_map.mpr ⟨_, inside, fetched⟩
    rw [image_decode] at member
    obtain ⟨original, listed, same⟩ := List.mem_map.mp member
    exact Option.some.inj same ▸ listed
  case isFalse => contradiction


theorem step_image (base : Val) (s : Cpu) (inst : Instr) (loaded : ImageLoaded base s.mem)
    (running : s.ms = none) (leaf : inst ∈ instructions)
    (frame : ∀ p n, (observe s inst).write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ImageLoaded base (step inst s).mem := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have same : (step load s).mem = s.mem := (VarintLength.X86_64.load_effect s running).2.2.1
    rwa [same]
  · rw [(copy_effect s running).2.2.1]; exact loaded
  · rw [(left_effect s running).2.2.1]; exact loaded
  · rw [storeLow_state s running]
    exact preserve_image_writeN loaded _ _ 8 (frame _ _ (by simp [storeLow, observe, Ea.addr, Ea.offset, Regs.get]))
  · rw [(right_effect s running).2.2.1]; exact loaded
  · rw [storeHigh_state s running]
    exact preserve_image_writeN loaded _ _ 8 (frame _ _ (by simp [storeHigh, observe, Ea.addr, Ea.offset, Regs.get]))
  · have same : (step zero s).mem = s.mem := (VarintLength.X86_64.zero_effect s running).2.2.1
    rwa [same]
  · have same : (step ret s).mem = s.mem := by
      simp [ret, step, Cpu.stopped, Op.lockIllegal, running, Cpu.setReg, Cpu.readMem, Regs.get, Regs.set,
        Value.writeView]
      split <;> simp [Cpu.halt, running]
    rwa [same]

theorem Retires.ambient {base : Val} {s t : Cpu} {events : List Observation}
    (run : Retires base s events t) (loaded : ImageLoaded base s.mem)
    (frame : ∀ e ∈ events, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    ambient t = ambient s := by
  induction run with
  | done => rfl
  | next running fetched rest ih =>
    have leaf := fetch_member loaded fetched
    have next := step_image base _ _ loaded running leaf (frame _ List.mem_cons_self)
    have env := step_ambient _ _ running leaf
    exact (ih next (fun e member => frame e (List.mem_cons_of_mem _ member))).trans env

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
theorem execution {base : Val} {s : Cpu}
    (loaded : ImageLoaded base s.mem) (running : s.ms = none) (entry : s.rip = base)
    (canonicalRet : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (stackSeparate : ∀ i < 8, ∀ j < 16, s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (codeSeparate : ∀ i < image.length, ∀ j < 16, base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    ∃ final, Retires base s (trace base s) final ∧ final.mem = writeOutput s ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.ms = none ∧ VarintLength.X86_64.Preserved final.regs s.regs := by
  let a := step load s
  let b := step copyReg a
  let c := step shiftLeft b
  let d := step storeLow c
  let e := step shiftRight d
  let f := step storeHigh e
  let g := step zero f
  let h := step ret g
  have effectA : ShiftEffect s a { s.regs with rdx := counter s } 3 :=
    VarintLength.X86_64.load_effect s running
  obtain ⟨ra, pa, ma, sa⟩ := effectA
  have effectB : ShiftEffect a b { a.regs with rcx := a.regs.rdx } 3 := copy_effect a sa
  obtain ⟨rb, pb, mb, sb⟩ := effectB
  have effectC : ShiftEffect b c { b.regs with rcx := lowWord b.regs.rcx } 4 := left_effect b sb
  obtain ⟨rc, pc, mc, sc⟩ := effectC
  have eqD : d = { c with mem := c.mem.writeSize .q c.regs.rsi c.regs.rcx, rip := c.rip + 3 } :=
    storeLow_state c sc
  have rd : d.regs = c.regs := by rw [eqD]
  have pd : d.rip = c.rip + 3 := by rw [eqD]
  have md : d.mem = c.mem.writeSize .q c.regs.rsi c.regs.rcx := by rw [eqD]
  have sd : d.ms = none := by rw [eqD]; exact sc
  have effectE : ShiftEffect d e { d.regs with rdx := highWord d.regs.rdx } 4 := right_effect d sd
  obtain ⟨re, pe, me, se⟩ := effectE
  have eqF : f = { e with mem := e.mem.writeSize .q (e.regs.rsi + 8) e.regs.rdx, rip := e.rip + 4 } :=
    storeHigh_state e se
  have rf : f.regs = e.regs := by rw [eqF]
  have pf : f.rip = e.rip + 4 := by rw [eqF]
  have mf : f.mem = e.mem.writeSize .q (e.regs.rsi + 8) e.regs.rdx := by rw [eqF]
  have sf : f.ms = none := by rw [eqF]; exact se
  have effectG : ShiftEffect f g { f.regs with rax := 0 } 2 := VarintLength.X86_64.zero_effect f sf
  obtain ⟨rg, pg, mg, sg⟩ := effectG
  have lowMem : d.mem = s.mem.writeSize .q s.regs.rsi (lowWord (counter s)) := by
    simp only [md, mc, mb, ma, rc, rb, ra]
  have wholeMem : g.mem = writeOutput s := by
    simp only [writeOutput, mg, mf, me, lowMem, re, rd, rc, rb, ra]
  have cast8 (p : Val) (j : Nat) : p + 8 + BitVec.ofNat 64 j = p + BitVec.ofNat 64 (8 + j) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl
  have stackRead : g.mem.readSize .q g.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    simp only [wholeMem, writeOutput, rg, rf, re, rd, rc, rb, ra]
    rw [readApart, readApart]
    · intro i hi j hj; exact stackSeparate i hi j (by omega)
    · intro i hi j hj; rw [cast8]; exact stackSeparate i hi _ (by omega)
  have effectH := VarintLength.X86_64.return_effect g sg (by simpa only [stackRead] using canonicalRet)
  change h.rip = g.mem.readSize .q g.regs.rsp ∧ h.mem = g.mem ∧
      h.regs = { g.regs with rsp := g.regs.rsp + 8 } ∧ h.ms = none at effectH
  obtain ⟨ph, mh, rh, sh⟩ := effectH
  refine ⟨h, ?_, mh.trans wholeMem, ?_, ?_, ph.trans stackRead, sh, ?_⟩
  · have liveA : ImageLoaded base a.mem := by rwa [ma]
    have liveB : ImageLoaded base b.mem := by rwa [mb]
    have liveC : ImageLoaded base c.mem := by rwa [mc]
    have liveD : ImageLoaded base d.mem := by
      rw [lowMem]
      apply preserve_image_writeN loaded _ _ 8
      intro i hi j hj; exact codeSeparate i hi j (by omega)
    have liveE : ImageLoaded base e.mem := by rwa [me]
    have liveF : ImageLoaded base f.mem := by
      rw [mf, re, rd, rc, rb, ra]
      apply preserve_image_writeN liveE _ _ 8
      intro i hi j hj; rw [cast8]; exact codeSeparate i hi _ (by omega)
    have liveG : ImageLoaded base g.mem := by rwa [mg]
    have fs := fetch_site base s 0 (by decide) loaded (by simpa [offsets] using entry)
    have fa := fetch_site base a 1 (by decide) liveA (by simp [pa, entry, offsets])
    have fb := fetch_site base b 2 (by decide) liveB (by simp [pb, pa, entry, offsets, BitVec.add_assoc])
    have fc := fetch_site base c 3 (by decide) liveC (by simp [pc, pb, pa, entry, offsets, BitVec.add_assoc])
    have fd := fetch_site base d 4 (by decide) liveD (by simp [pd, pc, pb, pa, entry, offsets, BitVec.add_assoc])
    have fe := fetch_site base e 5 (by decide) liveE (by simp [pe, pd, pc, pb, pa, entry, offsets, BitVec.add_assoc])
    have ff := fetch_site base f 6 (by decide) liveF (by simp [pf, pe, pd, pc, pb, pa, entry, offsets, BitVec.add_assoc])
    have fg := fetch_site base g 7 (by decide) liveG (by simp [pg, pf, pe, pd, pc, pb, pa, entry, offsets, BitVec.add_assoc])
    have run := Retires.next running fs (Retires.next sa fa (Retires.next sb fb (Retires.next sc fc
      (Retires.next sd fd (Retires.next se fe (Retires.next sf ff (Retires.next sg fg (Retires.done _))))))))
    change Retires base s
      [observe s load, observe a copyReg, observe b shiftLeft, observe c storeLow, observe d shiftRight,
       observe e storeHigh, observe f zero, observe g ret] h at run
    simpa [trace, observe, load, copyReg, shiftLeft, storeLow, shiftRight, storeHigh, zero, ret,
      Ea.addr, Ea.offset, Regs.get, entry, pa, pb, pc, pd, pe, pf, pg, ra, rb, rc, rd, re, rf, rg,
      BitVec.add_assoc] using run
  · simp only [rh, rg]
  · simp only [rh, rg, rf, re, rd, rc, rb, ra]
  · simp [VarintLength.X86_64.Preserved, rh, rg, rf, re, rd, rc, rb, ra]

end Libp2p.NoiseNonce.X86_64
