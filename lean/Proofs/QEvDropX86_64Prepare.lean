import Proofs.QEvDropX86_64Scan

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open Copy.X86_64 (quiet)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

private theorem preserve_image {base a : Val} {m : Mem} {word : Val}
    (wrapper : HasImage base m) (write : Disjoint base image.length a 8) :
    HasImage base (m.writeSize .q a word) := by
  have agreeing : Agree (m.writeSize .q a word) m base image.length :=
    (show Agree m m base image.length from fun _ _ => rfl).writeWord write
  unfold HasImage memoryImage at *
  refine Eq.trans ?_ wrapper
  apply List.map_congr_left
  intro i h
  rw [agreeing _ ⟨i, List.mem_range.mp h, rfl⟩]

private theorem and_full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem store_register (s : Cpu) (live : s.ms = none) (dest src : GPR)
    (disp : Val) (width : Nat) :
    let t := step ⟨.mov .q (.mem {base := some dest, disp}) (.reg src), width⟩ s
    t.mem = s.mem.writeSize .q (s.regs.get dest + disp) (s.regs.get src) ∧
      t.regs = s.regs ∧ t.rip = s.rip + BitVec.ofNat 64 width ∧ t.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get,
    Value.trunc, Size.mask, and_full]

private theorem sub_cursor (s : Cpu) (live : s.ms = none) :
    let t := step instructions[11]! s
    t.regs = {s.regs with rdx := s.regs.rdx - s.regs.rcx} ∧ t.mem = s.mem ∧
      t.rip = s.rip + 3#64 ∧ t.ms = none := by
  rw [show instructions[11]! = (⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, Flags.subResult, and_full]

private theorem lea_stack (s : Cpu) (live : s.ms = none) :
    let t := step instructions[22]! s
    t.regs = {s.regs with rsi := s.regs.rsp + 48} ∧ t.mem = s.mem ∧
      t.rip = s.rip + 5#64 ∧ t.ms = none := by
  rw [show instructions[22]! = (⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ : Instr) from rfl]
  simp [step, Cpu.stopped, Op.lockIllegal, live, Cpu.setReg, Cpu.setRip, Ea.offset, Regs.get,
    Regs.set, Value.writeView]

structure Position (base : Val) (i : Fin 26) (s : Cpu) : Prop where
  pc : s.rip = site base i.val
  ok : s.ms = none
  image : HasImage base s.mem

private theorem next_site (base : Val) (i j : Fin 26)
    (follows : offsets[i.val]! + instructions[i.val]!.len = offsets[j.val]!) :
    site base i.val + BitVec.ofNat 64 instructions[i.val]!.len = site base j.val := by
  unfold site
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, follows]

private theorem straight {base : Val} {i j : Fin 26} {s t : Cpu} {data : Copy.X86_64.Access}
    (atSite : Position base i s) (exec : step instructions[i.val]! s = t)
    (eventEq : observed s instructions[i.val]! = event base i.val data)
    (next : t.rip = s.rip + BitVec.ofNat 64 instructions[i.val]!.len)
    (follows : offsets[i.val]! + instructions[i.val]!.len = offsets[j.val]!)
    (live : t.ms = none) (loaded : HasImage base t.mem) :
    Step base s t (event base i.val data) ∧ Position base j t :=
  ⟨wrapper_step i atSite.image atSite.ok atSite.pc exec eventEq,
    ⟨next.trans ((congrArg (· + _) atSite.pc).trans (next_site base i j follows)), live, loaded⟩⟩

theorem advance_sub {base : Val} {s : Cpu} (atSite : Position base 11 s) :
    ∃ t, Step base s t (event base 11 quiet) ∧ Position base 12 t ∧
      t.regs = {s.regs with rdx := s.regs.rdx - s.regs.rcx} ∧ t.mem = s.mem := by
  obtain ⟨regs, memory, pc, live⟩ := sub_cursor s atSite.ok
  have step := straight (data := quiet) atSite rfl (by
    change (⟨s.rip, 3, none, none⟩ : Observation) = _
    rw [atSite.pc]
    rfl) pc (j := 12) rfl live (memory.symm ▸ atSite.image)
  exact ⟨_, step.1, step.2, regs, memory⟩

theorem write_register {base : Val} {s : Cpu} {i j : Fin 26} {dest src : GPR}
    {disp : Val} {width : Nat}
    (atSite : Position base i s)
    (inst : instructions[i.val]! = ⟨.mov .q (.mem {base := some dest, disp}) (.reg src), width⟩)
    (follows : offsets[i.val]! + width = offsets[j.val]!)
    (apart : Disjoint base image.length (s.regs.get dest + disp) 8) :
    ∃ t, Step base s t (event base i.val (none, some (s.regs.get dest + disp, 8))) ∧
      Position base j t ∧ t.regs = s.regs ∧
      t.mem = s.mem.writeSize .q (s.regs.get dest + disp) (s.regs.get src) := by
  let t := step instructions[i.val]! s
  have effect := store_register s atSite.ok dest src disp width
  rw [← inst] at effect
  obtain ⟨memory, regs, pc, live⟩ := effect
  have image := preserve_image (word := s.regs.get src) atSite.image apart
  have facts := straight (data := (none, some (s.regs.get dest + disp, 8))) atSite
    (t := t) rfl (by
      rw [inst]
      simp [observed, VarintPut.X86_64.observe, event, inst, atSite.pc, Ea.addr, Ea.offset])
    (by rw [inst]; exact pc) (by rw [inst]; exact follows) live (memory.symm ▸ image)
  exact ⟨t, facts.1, facts.2, regs, memory⟩

theorem write_immediate {base : Val} {s : Cpu} {i j : Fin 26} {disp word : Val} {width : Nat}
    (atSite : Position base i s)
    (inst : instructions[i.val]! = ⟨.mov .q (.mem {base := some .rsp, disp}) (.imm word), width⟩)
    (follows : offsets[i.val]! + width = offsets[j.val]!)
    (apart : Disjoint base image.length (s.regs.rsp + disp) 8) :
    ∃ t, Step base s t (event base i.val (none, some (s.regs.rsp + disp, 8))) ∧
      Position base j t ∧ t.regs = s.regs ∧
      t.mem = s.mem.writeSize .q (s.regs.rsp + disp) word := by
  let t := step instructions[i.val]! s
  have effect := QClose.X86_64.spill_immediate s atSite.ok disp word width
  rw [← inst] at effect
  obtain ⟨memory, regs, pc, live⟩ := effect
  have image := preserve_image (word := word) atSite.image apart
  have facts := straight (data := (none, some (s.regs.rsp + disp, 8))) atSite
    (t := t) rfl (by
      rw [inst]
      simp [observed, VarintPut.X86_64.observe, event, inst, atSite.pc, Ea.addr, Ea.offset, Regs.get])
    (by rw [inst]; exact pc) (by rw [inst]; exact follows) live (memory.symm ▸ image)
  exact ⟨t, facts.1, facts.2, regs, memory⟩

theorem plus_offset {base : Val} {s : Cpu} (atSite : Position base 13 s) :
    ∃ t, Step base s t (event base 13 quiet) ∧ Position base 14 t ∧
      t.regs = {s.regs with rcx := s.regs.rcx + 24} ∧ t.mem = s.mem := by
  obtain ⟨regs, memory, pc, live⟩ := MplexHeader.X86_64.add_effect s atSite.ok .rcx 24
  have facts := straight (data := quiet) atSite rfl (by
    change (⟨s.rip, 4, none, none⟩ : Observation) = _
    rw [atSite.pc]
    rfl) pc (j := 14) rfl live (memory.symm ▸ atSite.image)
  exact ⟨_, facts.1, facts.2, regs, memory⟩

theorem move_register {base : Val} {s : Cpu} {i j : Fin 26} {dst src : GPR} {width : Nat}
    (atSite : Position base i s)
    (inst : instructions[i.val]! = ⟨.mov .q (.reg dst) (.reg src), width⟩)
    (follows : offsets[i.val]! + width = offsets[j.val]!) :
    ∃ t, Step base s t (event base i.val quiet) ∧ Position base j t ∧
      t.regs = s.regs.set dst (s.regs.get src) ∧ t.mem = s.mem := by
  let t := step instructions[i.val]! s
  have effect := QClose.X86_64.move_register s atSite.ok dst src width
  rw [← inst] at effect
  obtain ⟨regs, memory, pc, live⟩ := effect
  have facts := straight (data := quiet) atSite (t := t) rfl (by
    rw [inst]
    change (⟨s.rip, width, none, none⟩ : Observation) = _
    simp only [event, inst, atSite.pc, quiet])
    (by rw [inst]; exact pc) (by rw [inst]; exact follows) live (memory.symm ▸ atSite.image)
  exact ⟨t, facts.1, facts.2, regs, memory⟩

theorem source_pointer {base : Val} {s : Cpu} (atSite : Position base 22 s) :
    ∃ t, Step base s t (event base 22 quiet) ∧ Position base 23 t ∧
      t.regs = {s.regs with rsi := s.regs.rsp + 48} ∧ t.mem = s.mem := by
  obtain ⟨regs, memory, pc, live⟩ := lea_stack s atSite.ok
  have facts := straight (data := quiet) atSite rfl (by
    change (⟨s.rip, 5, none, none⟩ : Observation) = _
    rw [atSite.pc]
    rfl) pc (j := 23) rfl live (memory.symm ▸ atSite.image)
  exact ⟨_, facts.1, facts.2, regs, memory⟩

theorem invoke_copy {base : Val} {s : Cpu} (atSite : Position base 23 s)
    (canonicalTarget : canonical (callee base) = true) :
    ∃ t, Step base s t (event base 23 (none, some (s.regs.rsp - 8, 8))) ∧
      t.rip = callee base ∧ t.ms = none ∧
      t.regs = {s.regs with rsp := s.regs.rsp - 8} ∧
      t.mem = s.mem.writeSize .q (s.regs.rsp - 8) (site base 24) := by
  have target : s.rip + 5#64 + (-81801#64) = callee base := by
    rw [atSite.pc, site, BitVec.add_assoc, BitVec.add_assoc, callee, BitVec.sub_eq_add_neg]
    rfl
  have ret : s.rip + 5#64 = site base 24 := by
    rw [atSite.pc, site, site, BitVec.add_assoc]
    rfl
  obtain ⟨pc, regs, mem, live⟩ := MplexHeader.X86_64.call_effect s atSite.ok (-81801#64)
    (target ▸ canonicalTarget)
  have exactStep : Step base s (step instructions[23]! s)
      (event base 23 (none, some (s.regs.rsp - 8, 8))) := by
    apply wrapper_step 23 atSite.image atSite.ok atSite.pc rfl
    change (⟨s.rip, 5, none, some (s.regs.rsp - 8, 8)⟩ : Observation) = _
    rw [atSite.pc]
    rfl
  exact ⟨_, exactStep, pc.trans target, live, regs, mem.trans (congrArg _ ret)⟩

def preparedMemory (base : Val) (s : Cpu) (records : Events) (accepted : Nat) : Mem :=
  let j := wordJob records accepted
  let counted := s.mem.writeSize .q (countAddress s) j.count
  let mode := counted.writeSize .q (slot s 8) j.mode
  let source := mode.writeSize .q (slot s 16) j.sourceExtent
  let extent := source.writeSize .q (slot s 24) j.stateExtent
  let origin := extent.writeSize .q (slot s 32) j.sourceOffset
  let destination := origin.writeSize .q (slot s 40) j.destinationOffset
  let length := destination.writeSize .q (slot s 48) j.count
  length.writeSize .q (slot s 0) (site base 24)

theorem slot_within (s : Cpu) (offset width : Nat) (fit : offset + width ≤ 88) :
    ∀ a, Span (slot s offset) width a → Span (frame s) 88 a := by
  intro a h
  exact subspan fit h

theorem state_count (s : Cpu) :
    ∀ a, Span (countAddress s) 8 a → Span (stateAddress s) (partOffset + capacity) a :=
  fun _ h => subspan (offset := 16) (by decide) h

theorem slot_after_sub (s : Cpu) (delta : Nat) :
    s.regs.rsp - 72#64 + BitVec.ofNat 64 delta = slot s (8 + delta) := by
  unfold slot frame
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have shift : s.regs.rsp - 72#64 = s.regs.rsp - 80#64 + 8#64 := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  exact congrArg (· + _) shift

theorem prepare_exec {base s records accepted scan}
    (e : Entry base s records accepted)
    (position : Position base 11 scan)
    (stack : scan.regs.rsp = s.regs.rsp - 72)
    (state : scan.regs.rdi = stateAddress s)
    (length : scan.regs.rdx = BitVec.ofNat 64 (byteCount records))
    (cursor : scan.regs.rcx = BitVec.ofNat 64 (removed records accepted))
    (memory : scan.mem = s.mem) :
    ∃ t, Retires base (prepareTrace base s) scan t ∧
      t.rip = callee base ∧ t.ms = none ∧ t.regs.rsp = slot s 0 ∧
      t.regs.rdi = slot s 8 ∧ t.regs.rsi = slot s 56 ∧ t.regs.rdx = stateAddress s ∧
      t.mem = preparedMemory base s records accepted ∧
      t.regs.rbx = scan.regs.rbx ∧ t.regs.rbp = scan.regs.rbp ∧ t.regs.r12 = scan.regs.r12 ∧
      t.regs.r13 = scan.regs.r13 ∧ t.regs.r14 = scan.regs.r14 ∧ t.regs.r15 = scan.regs.r15 := by
  have frameApart (offset : Nat) (fit : offset + 8 ≤ 88) :
      Disjoint base image.length (slot s offset) 8 :=
    fun a x y => e.wrapperFrame a x (slot_within s offset 8 fit a y)
  have countApart : Disjoint base image.length (countAddress s) 8 :=
    fun a x y => e.stateWrapper a (state_count s a y) x
  have countEq : BitVec.ofNat 64 (byteCount records) - BitVec.ofNat 64 (removed records accepted) =
      (wordJob records accepted).count := by
    have exact := count_conservation records accepted
    unfold wordJob copyJob
    change BitVec.ofNat 64 (byteCount records) - BitVec.ofNat 64 (removed records accepted) =
      BitVec.ofNat 64 (byteCount (remaining records accepted))
    rw [← exact, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨t11, s11, p12, r11, m11⟩ := advance_sub position
  have countSite : t11.regs.get .rdi + (16#64) = countAddress s := by
    rw [r11]
    change scan.regs.rdi + 16#64 = _
    rw [state]
    rfl
  obtain ⟨t12, s12, p13, r12, m12⟩ := write_register (j := 13) (dest := .rdi) (src := .rdx)
    (disp := 16) (width := 4) p12 rfl rfl (countSite.symm ▸ countApart)
  obtain ⟨t13, s13, p14, r13, m13⟩ := plus_offset p13
  have addr14 : t13.regs.rsp + (0#64) = slot s 8 := by
    rw [r13, r12, r11]
    change scan.regs.rsp + (0#64) = _
    rw [stack]
    exact slot_after_sub s 0
  obtain ⟨t14, s14, p15, r14, m14⟩ := write_immediate (j := 15)
    (disp := 0) (word := 1) (width := 8) p14 rfl rfl
    (addr14.symm ▸ frameApart 8 (by decide))
  have addr15 : t14.regs.rsp + (8#64) = slot s 16 := by
    rw [r14, r13, r12, r11]
    change scan.regs.rsp + (8#64) = _
    rw [stack]
    exact slot_after_sub s 8
  obtain ⟨t15, s15, p16, r15, m15⟩ := write_immediate (j := 16)
    (disp := 8) (word := 0) (width := 9) p15 rfl rfl
    (addr15.symm ▸ frameApart 16 (by decide))
  have addr16 : t15.regs.rsp + (16#64) = slot s 24 := by
    rw [r15, r14, r13, r12, r11]
    change scan.regs.rsp + (16#64) = _
    rw [stack]
    exact slot_after_sub s 16
  obtain ⟨t16, s16, p17, r16, m16⟩ := write_immediate (j := 17)
    (disp := 16) (word := 262168) (width := 9) p16 rfl rfl
    (addr16.symm ▸ frameApart 24 (by decide))
  have addr17 : t16.regs.rsp + (24#64) = slot s 32 := by
    rw [r16, r15, r14, r13, r12, r11]
    change scan.regs.rsp + (24#64) = _
    rw [stack]
    exact slot_after_sub s 24
  change t16.regs.get .rsp + (24#64) = _ at addr17
  obtain ⟨t17, s17, p18, r17, m17⟩ := write_register (j := 18)
    (dest := .rsp) (src := .rcx) (disp := 24) (width := 5) p17 rfl rfl
    (addr17.symm ▸ frameApart 32 (by decide))
  have addr18 : t17.regs.rsp + (32#64) = slot s 40 := by
    rw [r17, r16, r15, r14, r13, r12, r11]
    change scan.regs.rsp + (32#64) = _
    rw [stack]
    exact slot_after_sub s 32
  obtain ⟨t18, s18, p19, r18, m18⟩ := write_immediate (j := 19)
    (disp := 32) (word := 24) (width := 9) p18 rfl rfl
    (addr18.symm ▸ frameApart 40 (by decide))
  have addr19 : t18.regs.rsp + (40#64) = slot s 48 := by
    rw [r18, r17, r16, r15, r14, r13, r12, r11]
    change scan.regs.rsp + (40#64) = _
    rw [stack]
    exact slot_after_sub s 40
  change t18.regs.get .rsp + (40#64) = _ at addr19
  obtain ⟨t19, s19, p20, r19, m19⟩ := write_register (j := 20)
    (dest := .rsp) (src := .rdx) (disp := 40) (width := 5) p19 rfl rfl
    (addr19.symm ▸ frameApart 48 (by decide))
  obtain ⟨t20, s20, p21, r20, m20⟩ := move_register (j := 21)
    (dst := .rdx) (src := .rdi) (width := 3) p20 rfl rfl
  obtain ⟨t21, s21, p22, r21, m21⟩ := move_register (j := 22)
    (dst := .rdi) (src := .rsp) (width := 3) p21 rfl rfl
  obtain ⟨t22, s22, p23, r22, m22⟩ := source_pointer p22
  have leafCanonical : canonical (callee base) = true := by
    have h := e.leafCanonical 0
    change canonical (callee base + 0#64) = true at h
    simpa only [BitVec.add_zero] using h
  obtain ⟨t23, s23, pc, live, r23, m23⟩ := invoke_copy p23 leafCanonical
  have push : t22.regs.rsp - 8#64 = slot s 0 := by
    rw [r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12, r11]
    change scan.regs.rsp - 8#64 = _
    rw [stack, BitVec.sub_sub]
    simp [slot, frame]
  change Step base t11 t12 (event base 12 (none, some (t11.regs.get .rdi + 16#64, 8))) at s12
  change t12.mem = t11.mem.writeSize .q (t11.regs.get .rdi + 16#64) (t11.regs.get .rdx) at m12
  rw [countSite] at s12 m12
  change Step base t13 t14 (event base 14 (none, some (t13.regs.rsp + 0#64, 8))) at s14
  change t14.mem = t13.mem.writeSize .q (t13.regs.rsp + 0#64) (1) at m14
  rw [addr14] at s14 m14
  change Step base t14 t15 (event base 15 (none, some (t14.regs.rsp + 8#64, 8))) at s15
  change t15.mem = t14.mem.writeSize .q (t14.regs.rsp + 8#64) (0) at m15
  rw [addr15] at s15 m15
  change Step base t15 t16 (event base 16 (none, some (t15.regs.rsp + 16#64, 8))) at s16
  change t16.mem = t15.mem.writeSize .q (t15.regs.rsp + 16#64) (262168) at m16
  rw [addr16] at s16 m16
  change Step base t16 t17 (event base 17 (none, some (t16.regs.get .rsp + 24#64, 8))) at s17
  change t17.mem = t16.mem.writeSize .q (t16.regs.get .rsp + 24#64) (t16.regs.get .rcx) at m17
  rw [addr17] at s17 m17
  change Step base t17 t18 (event base 18 (none, some (t17.regs.rsp + 32#64, 8))) at s18
  change t18.mem = t17.mem.writeSize .q (t17.regs.rsp + 32#64) (24) at m18
  rw [addr18] at s18 m18
  change Step base t18 t19 (event base 19 (none, some (t18.regs.get .rsp + 40#64, 8))) at s19
  change t19.mem = t18.mem.writeSize .q (t18.regs.get .rsp + 40#64) (t18.regs.get .rdx) at m19
  rw [addr19] at s19 m19
  change Step base t22 t23 (event base 23 (none, some (t22.regs.rsp - 8#64, 8))) at s23
  change t23.mem = t22.mem.writeSize .q (t22.regs.rsp - 8#64) (site base 24) at m23
  rw [push] at s23 m23
  refine ⟨t23, ?_, pc, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact .next s11 (.next s12 (.next s13 (.next s14 (.next s15 (.next s16 (.next s17
      (.next s18 (.next s19 (.next s20 (.next s21 (.next s22 (.next s23 .done))))))))))))
  · rw [r23]
    exact push
  · rw [r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12, r11]
    change scan.regs.rsp = _
    rw [stack, ← BitVec.add_zero (s.regs.rsp - 72)]
    exact slot_after_sub s 0
  · rw [r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12, r11]
    change scan.regs.rsp + 48#64 = _
    rw [stack]
    exact slot_after_sub s 48
  · rw [r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12, r11]
    exact state
  · rw [m23, m22, m21, m20, m19, m18, m17, m16, m15, m14, m13, m12, m11, memory]
    simp only [r19, r18, r17, r16, r15, r14, r13, r12, r11, Regs.get]
    rw [length, cursor, countEq]
    have source : BitVec.ofNat 64 (removed records accepted) + (24 : Val) =
        (wordJob records accepted).sourceOffset := by
      change BitVec.ofNat 64 (removed records accepted) + 24#64 =
        BitVec.ofNat 64 (24 + removed records accepted)
      rw [BitVec.ofNat_add]
      exact BitVec.add_comm _ _
    rw [source]
    rfl
  all_goals simp only [r23, r22, r21, r20, r19, r18, r17, r16, r15, r14, r13, r12, r11, Regs.set]

end Libp2p.QEvDrop.X86_64
