import Proofs.FanoutClearTopicX86_64Decision
import Proofs.FanoutClearTopicX86_64Scratch

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open QClose.X86_64 (load_word)

set_option maxRecDepth 14000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

def masked (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  step instructions[23]! (chosen base s u n)

def flagsStored (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  { (masked base s u n) with
    rip := site base 25
    mem := u.mem.writeSize .q ((input s).flagsAddress n) (clear ((input s).flags n))}

def countLoaded (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  ((flagsStored base s u n).setReg .q .rcx (BitVec.ofNat 64 ((input s).remaining n))).setRip (site base 26)

def countLowered (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  step instructions[26]! (countLoaded base s u n)

def countStored (base : Val) (s u : Cpu) (n : Nat) : Cpu :=
  { (countLowered base s u n) with
    rip := site base 28
    mem := (flagsStored base s u n).mem.writeSize .q (input s).countAddress
      (BitVec.ofNat 64 ((input s).remaining (n+1)))}

private theorem allBits (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem storeEffect (s : Cpu) (live : s.ms = none) (dst src : GPR) (disp : Val) (width : Nat) :
    step ⟨.mov .q (.mem {base := some dst, disp}) (.reg src), width⟩ s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get dst + disp) (s.regs.get src)
        rip := s.rip + BitVec.ofNat 64 width } := by
  simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allBits]

private theorem flagCountSeparate {s : Cpu} (g : (input s).Geometry) {n : Nat} (valid : n < (input s).peers) :
    Disjoint (input s).countAddress 8 ((input s).flagsAddress n) 8 := by
  have span := g.stateSpan
  rcases countOutsideRow g valid with earlier | later
  · exact distinctOffsets earlier (by have := flagsFits g valid; omega)
  · intro a count flags
    exact distinctOffsets later (by have := countFits g; omega) a flags count

theorem storeImage {base : Val} {s : Cpu} {mem : Mem} (e : Entry base s)
    (image : HasImage base mem) (p v : Val)
    (inside : ∀ a, Span p 8 a → Span (input s).state (input s).bytes a) :
    HasImage base (mem.writeSize .q p v) :=
  stackImage ((show Agree mem mem base 123 from fun _ _ => rfl).writeWord
    (fun a code bytes => e.stateCode a (inside a bytes) code)) image

theorem clearMarked {base : Val} {s t u : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) (r : Returned base s t u n) (valid : n < (input s).peers)
    (marked : member ((input s).flags n) = true) :
    Retires base ([23,24,25,26,27].map (access base s n)) (chosen base s u n) (countStored base s u n) ∧
    (countStored base s u n).ms = none ∧
    (countStored base s u n).regs = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx
      (BitVec.ofNat 64 ((input s).remaining (n+1))) := by
  let a := chosen base s u n
  let b := masked base s u n
  let c := flagsStored base s u n
  let d := countLoaded base s u n
  let f := countLowered base s u n
  let g := countStored base s u n
  obtain ⟨_, ar, am, al⟩ := testMember e h r valid
  obtain ⟨_, regs, _, _⟩ := rowRead e h r valid
  have aRegs : a.regs = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx ((input s).flags n) := ar.trans regs
  have aFlags : a.regs.rcx = (input s).flags n := congrArg Regs.rcx aRegs
  have aPc : a.rip = site base 23 := by simp [a, chosen, marked, Cpu.setRip]
  have aImage : HasImage base a.mem := am ▸ returnedImage e h r
  have bEffect : b =
      (((a.undefBit.2).setFlags (Flags.logic .q (clear ((input s).flags n)) a.undefBit.1 a.flags)).setReg
        .q .rcx (clear ((input s).flags n))).setRip (site base 24) := by
    change step ⟨.bin .and .q (.reg .rcx) (.imm (-5#64)), 4⟩ a = _
    have next : a.rip + 4#64 = site base 24 := by
      rw [aPc]
      change base + 80#64 + 4#64 = base + 84#64
      rw [BitVec.add_assoc]
      rfl
    simp [step, Cpu.stopped, Op.lockIllegal, show a.ms = none from al, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Regs.get, Value.trunc, Size.mask, allBits,
      aFlags, clearMask, next]
  have bRegs : b.regs = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx (clear ((input s).flags n)) := by
    rw [bEffect]
    change a.regs.set .rcx (Value.writeView .q a.regs.rcx (clear ((input s).flags n))) = _
    rw [aRegs]
    rfl
  have bm : b.mem = u.mem := by rw [bEffect]; exact am
  have bl : b.ms = none := by rw [bEffect]; exact al
  have bp : b.rip = site base 24 := by rw [bEffect]; rfl
  have bRax := congrArg Regs.rax bRegs
  have bRcx := congrArg Regs.rcx bRegs
  have e23 : Step base a b (access base s n 23) := by
    have edge := wrapperStep 23 aImage al aPc
    change Step base a b (a.rip,[]) at edge
    rwa [aPc] at edge
  have e24 : Step base b c (access base s n 24) := by
    have edge := wrapperStep 24 (bm ▸ returnedImage e h r) bl bp
    have obs : observation b instructions[24]! = access base s n 24 := by
      change (b.rip,[(true,Ea.addr {base := some .rax} b _,8)]) = _
      simp [Ea.addr, Ea.offset, Regs.get, bp, access, accessData, show b.regs.rax = (input s).flagsAddress n from bRax]
    have effect : step instructions[24]! b = c := by
      have next : b.rip + 3#64 = site base 25 := by
        rw [bp]
        change base + 84#64 + 3#64 = base + 87#64
        rw [BitVec.add_assoc]
        rfl
      change step ⟨.mov .q (.mem {base := some .rax}) (.reg .rcx), 3⟩ b = _
      rw [storeEffect b bl .rax .rcx 0 3]
      simp [Regs.get, show b.regs.rax = (input s).flagsAddress n from bRax,
        show b.regs.rcx = clear ((input s).flags n) from bRcx, bm, next, c, flagsStored, b]
    change Step base b (step instructions[24]! b) (observation b instructions[24]!) at edge
    rwa [effect, obs] at edge
  have cl : c.ms = none := bl
  have imageC : HasImage base c.mem := storeImage e (returnedImage e h r) _ _ (fun _ =>
    subspan (flagsFits e.geometry valid))
  have countAddr : c.regs.rbp + 296#64 = (input s).countAddress := by
    change b.regs.rbp + 296#64 = _
    rw [bRegs]
    change u.regs.rbp + 296#64 = _
    simp [r.topicAddr, Input.countAddress, address, BitVec.ofNat_add, BitVec.add_assoc, fanoutCountField]
  have countValue : c.mem.readSize .q (input s).countAddress = BitVec.ofNat 64 ((input s).remaining n) :=
    (readWord_disjoint _ _ _ _ (flagCountSeparate e.geometry valid)).trans (returnedCount e h r)
  have e25 : Step base c d (access base s n 25) := by
    have edge := wrapperStep 25 imageC cl rfl
    have obs : observation c instructions[25]! = access base s n 25 := by
      change (site base 25, [(false,Ea.addr {base := some .rbp, disp := 296} c _,8)]) = _
      have disp : ((296 : Int) : Val) = 296#64 := rfl
      simp [Ea.addr,Ea.offset,Regs.get,disp,countAddr, access, accessData]
    have effect : step instructions[25]! c = d := by
      change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 296#64}), 7⟩ c = _
      have next : c.rip + 7#64 = site base 26 := by
        change base + 87#64 + 7#64 = base + 94#64
        rw [BitVec.add_assoc]
        rfl
      simp [step, Cpu.stopped, Op.lockIllegal, cl, wellFormed2, Operand.isMem, Cpu.readOperand,
        Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, countAddr, countValue,
        next, d, countLoaded, c]
    change Step base c (step instructions[25]! c) (observation c instructions[25]!) at edge
    rwa [effect, obs] at edge
  have dl : d.ms = none := cl
  have dCount : d.regs.rcx = BitVec.ofNat 64 ((input s).remaining n) := rfl
  have fEffect : f = ((d.setFlags (Flags.sub .q (BitVec.ofNat 64 ((input s).remaining n)) 1#64 d.flags)).setReg
    .q .rcx (BitVec.ofNat 64 ((input s).remaining (n+1)))).setRip (site base 27) := by
    change step ⟨.bin .sub .q (.reg .rcx) (.imm 1#64), 4⟩ d = _
    have next : d.rip + 4#64 = site base 27 := by
      change base + 94#64 + 4#64 = base + 98#64
      rw [BitVec.add_assoc]
      rfl
    simp [step, Cpu.stopped, Op.lockIllegal, dl, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc,
      Size.mask, allBits, dCount, next, Flags.subResult]
    all_goals rw [show BitVec.ofNat 64 ((input s).remaining n) - 1#64 =
      BitVec.ofNat 64 ((input s).remaining (n + 1)) from remainingDecrement valid marked]
    simp [dl, Cpu.setReg, Cpu.setRip]
  have fRegs : f.regs = (u.regs.set .rax ((input s).flagsAddress n)).set .rcx (BitVec.ofNat 64 ((input s).remaining (n+1))) := by
    rw [fEffect]
    change (b.regs.set .rcx _).set .rcx _ = _
    rw [bRegs]
    rfl
  have fl : f.ms = none := by rw [fEffect]; exact dl
  have fp : f.rip = site base 27 := by rw [fEffect]; rfl
  have fm : f.mem = c.mem := by rw [fEffect]; rfl
  have e26 : Step base d f (access base s n 26) := wrapperStep 26 imageC dl rfl
  have e27 : Step base f g (access base s n 27) := by
    have edge := wrapperStep 27 (fm ▸ imageC) fl fp
    have addr : f.regs.rbp + 296#64 = (input s).countAddress := by
      rw [fRegs]
      change u.regs.rbp + 296#64 = _
      simp [r.topicAddr, Input.countAddress, address, BitVec.ofNat_add, BitVec.add_assoc, fanoutCountField]
    have obs : observation f instructions[27]! = access base s n 27 := by
      change (f.rip, [(true,Ea.addr {base := some .rbp, disp := 296} f _,8)]) = _
      have disp : ((296 : Int) : Val) = 296#64 := rfl
      simp [Ea.addr,Ea.offset,Regs.get,disp,addr,fp, access, accessData]
    have effect : step instructions[27]! f = g := by
      change step ⟨.mov .q (.mem {base := some .rbp, disp := 296#64}) (.reg .rcx), 7⟩ f = _
      have next : f.rip + 7#64 = site base 28 := by
        rw [fp]
        change base + 98#64 + 7#64 = base + 105#64
        rw [BitVec.add_assoc]
        rfl
      rw [storeEffect f fl, show BitVec.ofNat 64 7 = 7#64 from rfl, next]
      simp [Regs.get, addr, show f.regs.rcx = BitVec.ofNat 64 ((input s).remaining (n+1)) from congrArg Regs.rcx fRegs,
        fm, g, countStored, c, f]
    change Step base f (step instructions[27]! f) (observation f instructions[27]!) at edge
    rwa [effect, obs] at edge
  exact ⟨.next e23 (.next e24 (.next e25 (.next e26 (.next e27 (.done _))))), fl, fRegs⟩

end Libp2p.FanoutClearTopic.X86_64
