import Proofs.AppStreamARM64Effects
import Proofs.AppStreamARM64Memory

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree)
open Slot.ARM64 (x3 x4 x5)
open Handle.ARM64 (write)

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

set_option maxRecDepth 6000
set_option maxHeartbeats 300000

def restoreArgs (base : Val) (s mid : State) : State :=
  { mid with regs := (mid.regs.write 3#5 (node s)).write 4#5 (output s), pc := site base 6 }

def readOffset (base : Val) (s mid : State) (g : Geometry) : State :=
  let p := restoreArgs base s mid
  { p with regs := p.regs.write 5#5 (BitVec.ofNat 64 (live s g)), pc := site base 7 }

theorem resumeAlignment {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) : mid.spAligned = true := by
  apply (sp_alignment mid).mpr
  rw [called.sp, frameNat s (by have := e.frameExtent; omega)]
  have := e.frameExtent
  have := e.alignedStack
  omega

theorem resumeRead {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) (i : Fin 6) :
    mid.mem.canRead (frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  apply midCanRead called
  have here : frame s + BitVec.ofNat 64 (8 * i.val) =
      wholeFrame s + BitVec.ofNat 64 (8 * (6 + i.val)) := by
    rw [frame_delta, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  rw [here]
  exact e.stackRead ⟨6 + i.val, by have := i.isLt; omega⟩

theorem resumeArgs {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    Step base mid (restoreArgs base s mid)
      (site base 5, [(frame s + 16, 8, false), (frame s + 24, 8, false)]) := by
  have r0 : mid.mem.canRead (frame s + 16) 8 = true := resumeRead e called 2
  have r1 : mid.mem.canRead (frame s + 24) 8 = true := resumeRead e called 3
  have plus : mid.sp + 16 + 8#64 = frame s + 24 := by
    rw [called.sp, BitVec.add_assoc]
    rfl
  have slot0 : mid.mem.read64 (frame s + 16) = node s := midWord called 2
  have slot1 : mid.mem.read64 (frame s + 24) = output s := midWord called 3
  have image := appImageAgree e.image (midAgree called e.appFrame)
  have run := called.status.trans e.running
  have aligned := resumeAlignment e called
  have addresses : observed mid instructions[5]! =
      (site base 5, [(frame s + 16, 8, false), (frame s + 24, 8, false)]) := by
    change (mid.pc, [(mid.sp + 16, 8, false), (mid.sp + 16 + 8#64, 8, false)]) = _
    rw [called.pc, plus, called.sp]
  refine setupRetire 5 image run called.pc ⟨?_, fun _ => aligned⟩ ?_ addresses
  · intro a n w member
    change (a, n, w) ∈ (observed mid instructions[5]!).2 at member
    have access := congrArg Prod.snd addresses
    rw [access] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact r0
    · exact r1
  · change (program base).evalInst (.ldp .W64 false x3 x4 (.Offset .sp 16)) mid = _
    rw [pairLoad _ _ _ _ _ aligned (by rw [called.sp]; exact r0) (by rw [plus]; exact r1)]
    rw [plus, called.sp, slot0, slot1]
    change {mid with
      regs := (mid.regs.write 3#5 (node s)).write 4#5 (output s)
      pc := mid.pc + 4#64 } = _
    rw [called.pc, nextSite]
    rfl

theorem resumeOffset {base : Val} {s mid : State} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (called : NestedResult base s g mid) :
    Step base (restoreArgs base s mid) (readOffset base s mid g)
      (site base 6, [(callOutput s, 8, false)]) := by
  let p := restoreArgs base s mid
  have atOutput : p.sp + 32 = callOutput s := by
    change mid.sp + 32 = _
    rw [called.sp]
    rfl
  have r : p.mem.canRead (callOutput s) 8 = true := resumeRead e called 4
  have aligned : p.spAligned = true := by
    change mid.spAligned = true
    exact resumeAlignment e called
  have image : HasImage base p.mem := appImageAgree e.image (midAgree called e.appFrame)
  have run : p.status = .Running := called.status.trans e.running
  have addresses : observed p instructions[6]! = (site base 6, [(callOutput s, 8, false)]) := by
    change (site base 6, [(p.sp + 32, 8, false)]) = _
    rw [atOutput]
  refine setupRetire (s := p) 6 image run rfl
    ⟨oneAccess (congrArg Prod.snd addresses) r, fun _ => aligned⟩ ?_ addresses
  change (program base).evalInst (.ldr .W64 .X64 false x5 (.Offset .sp 32)) p = _
  rw [stackLoad _ _ _ _ aligned (by rw [atOutput]; exact r), atOutput]
  have word : p.mem.read64 (callOutput s) = BitVec.ofNat 64 (live s g) := called.readOffset
  rw [Handle.ARM64.load, word]
  change {p with regs := p.regs.write 5#5 (BitVec.ofNat 64 (live s g)), pc := site base 6 + 4#64} = _
  rw [nextSite]
  rfl

end Libp2p.AppStream.ARM64
