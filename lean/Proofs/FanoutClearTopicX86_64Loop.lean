import Proofs.FanoutClearTopicX86_64Prefix
import Std.Tactic.BVDecide

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def scratch (base : Val) (s : Cpu) (m : Mem) (n : Nat) : Mem :=
  (((m.writeSize .q (slot s 1) (BitVec.ofNat 64 n)).writeSize .q
      (slot s 2) (BitVec.ofNat 64 (input s).topic)).writeSize .q
        (slot s 0) (resume base)).writeSize .q (slot s 3) (BitVec.ofNat 64 ((input s).flagsOffset n))

def activeMemory (base : Val) (s : Cpu) (n : Nat) : Mem :=
  let m := writeWords (saveR13 s).mem (stateWrites s n)
  if n = 0 then m else scratch base s m (n-1)

structure Header (base : Val) (s t : Cpu) (n : Nat) : Prop where
  bound : n ≤ (input s).peers
  rip : t.rip = site base 10
  running : t.ms = none
  stack : t.regs.rsp = slot s 1
  state : t.regs.rbx = (input s).state
  topicAddress : t.regs.rbp = address (input s).state (input s).topicOffset
  peerIndex : t.regs.r12 = BitVec.ofNat 64 n
  topicIndex : t.regs.r13 = BitVec.ofNat 64 (input s).topic
  memory : VarintLength.X86_64.ReadEq t.mem (activeMemory base s n)

theorem startScan {base : Val} {s : Cpu} (e : Entry base s) :
    Retires base ((List.range 10).map (access base s 0)) s (initializeScan s) ∧
    Header base s (initializeScan s) 0 := by
  obtain ⟨run, stack, pc, running, memory, state, topicAddr, peer, topic⟩ := prefixRetires e
  exact ⟨run, ⟨Nat.zero_le _, pc, running, stack, state, topicAddr, peer, topic, fun _ => by simpa only [activeMemory, if_pos rfl] using congrArg (fun m : Mem => m.read _) memory⟩⟩

theorem scratchFrame (base : Val) (s : Cpu) (m : Mem) (i : Nat) {p : Val} {n : Nat}
    (apart : Disjoint p n (frame s) 72) : Agree (scratch base s m i) m p n := by
  have word (k : Nat) (fit : k < 9) : Disjoint p n (slot s k) 8 :=
    fun a kept touched => apart a kept (slotFrame s fit touched)
  exact ((((show Agree m m p n from fun _ _ => rfl).writeWord
    (word 1 (by decide))).writeWord (word 2 (by decide))).writeWord
    (word 0 (by decide))).writeWord (word 3 (by decide))

theorem activeFrame (base : Val) (s : Cpu) (i : Nat) {p : Val} {n : Nat}
    (apart : Disjoint p n (frame s) 72) :
    Agree (activeMemory base s i) (writeWords (saveR13 s).mem (stateWrites s i)) p n := by
  unfold activeMemory
  split
  · exact fun _ _ => rfl
  · exact scratchFrame _ _ _ _ apart

theorem loopImage {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) : HasImage base t.mem := by
  have frameAway : Disjoint base 123 (frame s) 72 := fun a code stack => e.frameCode a stack code
  have stateAway : Disjoint base 123 (input s).state (input s).bytes := fun a code state => e.stateCode a state code
  exact stackImage (Agree.trans (fun a _ => h.memory a) (Agree.trans (activeFrame base s n frameAway)
    (Agree.trans (updatesFrame e.geometry _ h.bound stateAway) (savedFrame s frameAway)))) e.image

theorem headerWord {base : Val} {s t : Cpu} {n offset : Nat} (e : Entry base s)
    (h : Header base s t n) (fits : offset + 8 ≤ 2008) :
    t.mem.readSize .q (address (input s).state offset) = s.mem.readSize .q (address (input s).state offset) := by
  have frameAway : Disjoint (input s).state (input s).bytes (frame s) 72 :=
    fun a state stk => e.frameState a stk state
  have fit := Nat.le_trans fits (stateHeaderFits e.geometry)
  exact MplexHeader.X86_64.Memory.Agree.readWord
    (Agree.trans (fun a _ => h.memory a) (Agree.trans (Agree.subspan (activeFrame base s n frameAway) fit)
      (Agree.trans (Agree.subspan (updatesHeader e.geometry _ h.bound) fits)
        (Agree.subspan (savedFrame s frameAway) fit))))

def peerCountValue (s : Cpu) : Val := s.mem.readSize .q (address (input s).state peerCountField)

def compared (base : Val) (s t : Cpu) (n : Nat) : Cpu :=
  (t.setFlags (Flags.sub .q (BitVec.ofNat 64 n) (peerCountValue s) t.flags)).setRip (site base 11)

theorem compareCount {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) : Step base t (compared base s t n) (access base s n 10) := by
  have code := loopImage e h
  have run := wrapperStep 10 code h.running h.rip
  change Step base t (step instructions[10]! t) (observation t instructions[10]!) at run
  have addr : t.regs.rbx + 1336#64 = address (input s).state peerCountField := by
    rw [h.state]
    rfl
  have obs : observation t instructions[10]! = access base s n 10 := by
    change (t.rip, [(false, Ea.addr {base := some .rbx, disp := 1336} t (t.rip + 7#64), 8)]) = _
    simp [Ea.addr, Ea.offset, Regs.get, addr, h.rip, access, accessData]
  have effect : step instructions[10]! t = compared base s t n := by
    change step ⟨.bin .cmp .q (.reg .r12) (memory .rbx 1336), 7⟩ t = _
    have word := headerWord (offset := peerCountField) e h (by decide)
    have next : t.rip + 7#64 = site base 11 := by
      rw [h.rip]
      change base + 26#64 + 7#64 = base + 33#64
      rw [BitVec.add_assoc]
      rfl
    have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [step, Cpu.stopped, Op.lockIllegal, h.running, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.readMem, Ea.addr, Ea.offset, memory, Regs.get,
      Value.trunc, Size.mask, mask, addr, word, next, h.peerIndex, compared, peerCountValue]
    have disp : ((1336 : Int) : Val) = 1336#64 := rfl
    simp only [disp, addr, word, and_self]
  rwa [obs, effect] at run

private theorem unsignedBelow (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).cf = BitVec.ult left right := by
  simp [Flags.sub, Value.trunc, Size.mask, Flags.fromResult, BitVec.ult]
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Flags.subCF, Value.uval, Size.mask, mask]

def selected (base : Val) (s t : Cpu) (n : Nat) : Cpu :=
  (compared base s t n).setRip (site base (if n < (input s).peers then 12 else 30))

theorem branchByCount {base : Val} {s t : Cpu} {n : Nat} (e : Entry base s)
    (h : Header base s t n) :
    Step base (compared base s t n) (selected base s t n) (access base s n 11) := by
  let stage := compared base s t n
  have loaded : HasImage base stage.mem := by change HasImage base t.mem; exact loopImage e h
  have run := wrapperStep (s := stage) 11 loaded h.running rfl
  change Step base stage (step instructions[11]! stage) (access base s n 11) at run
  have eval : step instructions[11]! stage = selected base s t n := by
    change step ⟨.jcc .ae 75, 2⟩ stage = _
    have size : n < 2^64 := by
      have maximum := e.geometry.peerTopicLayout.peersBound
      unfold PeerTopicAt.maxPeers at maximum
      have := h.bound
      omega
    have compare : BitVec.ult (BitVec.ofNat 64 n) (peerCountValue s) =
        decide (n < (input s).peers) := by
      have word : (peerCountValue s).toNat = (input s).peers := rfl
      simp [BitVec.ult, word, Nat.mod_eq_of_lt size]
    have flag : Cc.eval .ae stage.flags = !(decide (n < (input s).peers)) := by
      change (!(Flags.sub .q (BitVec.ofNat 64 n) (peerCountValue s) t.flags).cf) = !decide (n < (input s).peers)
      rw [unsignedBelow, compare]
    have hit : stage.rip + 2#64 + 75#64 = site base 30 := by
      change base + 33#64 + 2#64 + 75#64 = base + 110#64
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    have next : stage.rip + 2#64 = site base 12 := by
      change base + 33#64 + 2#64 = base + 35#64
      rw [BitVec.add_assoc]
      rfl
    have canonicalTarget : canonical (site base 30) = true := e.wrapperCanonical 110
    by_cases inside : n < (input s).peers
    · simp [step, Cpu.stopped, Op.lockIllegal, show stage.ms = none from h.running, flag, inside,
        next, selected, stage]
    · simp [step, Cpu.stopped, Op.lockIllegal, show stage.ms = none from h.running, flag, inside,
        hit, Cpu.setRipChecked, canonicalTarget, Cpu.setRip, selected, stage]
  rwa [eval] at run

end Libp2p.FanoutClearTopic.X86_64
