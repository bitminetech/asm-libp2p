import Proofs.AppStreamX86_64Memory

namespace Libp2p.AppStream.X86_64

open X86

variable [Placement] [Stream.X86_64.Placement]

set_option maxRecDepth 1000000
set_option maxHeartbeats 600000

def restoreNode (mid : Cpu) : Cpu := effect 5 mid
def restoreOutput (mid : Cpu) : Cpu := effect 6 (restoreNode mid)
def restoreLive (mid : Cpu) : Cpu := effect 7 (restoreOutput mid)
def testLive (mid : Cpu) : Cpu := effect 8 (restoreLive mid)

omit [Placement] [Stream.X86_64.Placement] in
private theorem next5 (base : Val) : site base 5 + 5#64 = site base 6 := by
  simp only [site, BitVec.add_assoc]
  rfl

omit [Placement] [Stream.X86_64.Placement] in
private theorem next6 (base : Val) : site base 6 + 5#64 = site base 7 := by
  simp only [site, BitVec.add_assoc]
  rfl

omit [Placement] [Stream.X86_64.Placement] in
private theorem next7 (base : Val) : site base 7 + 5#64 = site base 8 := by
  simp only [site, BitVec.add_assoc]
  rfl

omit [Placement] [Stream.X86_64.Placement] in
private theorem next8 (base : Val) : site base 8 + 3#64 = site base 9 := by
  simp only [site, BitVec.add_assoc]
  rfl

theorem resume {base : Val} {s mid : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    Retires base [(site base 5, [(false, frame s + 32, 8)]),
      (site base 6, [(false, frame s + 40, 8)]),
      (site base 7, [(false, frame s + 48, 8)]), (site base 8, [])] mid (testLive mid) ∧
    (testLive mid).ms = none ∧ (testLive mid).rip = site base 9 ∧
    (testLive mid).regs.rsp = frame s ∧ (testLive mid).regs.rdi = s.regs.rdi ∧
    (testLive mid).regs.rdx = s.regs.rdx ∧
    (testLive mid).regs.rax = BitVec.ofNat 64 (live s g) ∧ (testLive mid).mem = mid.mem := by
  have image := imageAgree (midAgree e called e.appFrame) e.wrapper
  let a := restoreNode mid
  let b := restoreOutput mid
  let c := restoreLive mid
  have pcA : a.rip = site base 6 := by
    change mid.rip + 5#64 = _
    rw [called.entry, next5]
  have pcB : b.rip = site base 7 := by
    change a.rip + 5#64 = _
    rw [pcA, next6]
  have pcC : c.rip = site base 8 := by
    change b.rip + 5#64 = _
    rw [pcB, next7]
  have nodeA : a.regs.rdi = s.regs.rdi := by
    change mid.mem.readSize .q (mid.regs.rsp + 32) = _
    rw [called.stack]
    exact (midSaved e called).1
  have outB : b.regs.rdx = s.regs.rdx := by
    change mid.mem.readSize .q (mid.regs.rsp + 40) = _
    rw [called.stack]
    exact (midSaved e called).2.1
  have liveC : c.regs.rax = BitVec.ofNat 64 (live s g) := by
    change mid.mem.readSize .q (mid.regs.rsp + 48) = _
    rw [called.stack]
    exact called.readOffset
  have at5 : Step base mid a (site base 5, [(false, frame s + 32, 8)]) := by
    refine retireAt 5 image called.running called.entry (instructionEffect5 _ called.running) ?_
    change (mid.rip, [(false, mid.regs.rsp + 0#64 + 32#64, 8)]) = _
    rw [BitVec.add_zero, called.entry, called.stack]
    rfl
  have at6 : Step base a b (site base 6, [(false, frame s + 40, 8)]) := by
    refine retireAt (s := a) 6 image called.running pcA (instructionEffect6 _ called.running) ?_
    change (a.rip, [(false, mid.regs.rsp + 0#64 + 40#64, 8)]) = _
    rw [BitVec.add_zero, pcA, called.stack]
    rfl
  have at7 : Step base b c (site base 7, [(false, frame s + 48, 8)]) := by
    refine retireAt (s := b) 7 image called.running pcB (instructionEffect7 _ called.running) ?_
    change (b.rip, [(false, mid.regs.rsp + 0#64 + 48#64, 8)]) = _
    rw [BitVec.add_zero, pcB, called.stack]
    rfl
  have at8 : Step base c (testLive mid) (site base 8, []) := by
    refine retireAt (s := c) 8 image called.running pcC (instructionEffect8 _ called.running) ?_
    change (c.rip, []) = _
    rw [pcC]
  refine ⟨.next at5 (.next at6 (.next at7 (.next at8 (.done _)))), called.running, ?_,
    called.stack, nodeA, outB, liveC, rfl⟩
  change c.rip + 3#64 = _
  rw [pcC, next8]

end Libp2p.AppStream.X86_64
