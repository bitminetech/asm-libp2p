import Proofs.ByteComparisonARM64Prefix

namespace Libp2p.ByteComparison.ARM64

open Arm64
open ByteEquality.ARM64 (Address Event)

def spilled (s : State) : State :=
  { s with mem := frameMemory s, sp := frameBase s, pc := s.pc + 4#64 }

theorem spilled_pc (s : State) : (spilled s).pc = s.pc + 4#64 := rfl

theorem spilled_mem (s : State) : (spilled s).mem = frameMemory s := rfl

theorem spilled_live (s : State) : (spilled s).status = s.status := by
  unfold spilled
  rfl

theorem spilled_sp (s : State) : (spilled s).sp = frameBase s := rfl

private theorem spill_update (s : State) (mem : Memory) (sp : Address) :
    ((s.setMem mem).writeReg64 .sp sp).advancePC =
      { s with mem, sp, pc := s.pc + 4#64 } := rfl

set_option maxRecDepth 4096 in
theorem spill_event {base : Address} {s : State} (image : ImageLoaded base s.mem)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (frameBase s) 8 = true)
    (w1 : s.mem.canWrite (frameBase s + 8#64) 8 = true)
    (pc : s.pc = pcAt base 0) (live : s.status = .Running) :
    Run base [(pcAt base 0, [⟨frameBase s, 8, true⟩, ⟨frameBase s + 8#64, 8, true⟩])]
      s (spilled s) := by
  have effect : (program base).evalInst instructions[0]! s = spilled s := by
    rw [spill_frame base s aligned w0 w1]
    exact spill_update s (frameMemory s) (frameBase s)
  have got := single image 0 live pc effect
  have address : s.sp - 8#64 = frameBase s + 8#64 := by
    simp only [frameBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have address' : s.sp - 16#64 = frameBase s := by
    simp only [frameBase, BitVec.sub_eq_add_neg]
    rfl
  simpa only [pc, accessAt, address, address'] using got

theorem frame_pointer_event {base : Address} {s : State}
    (image : ImageLoaded base (frameMemory s))
    (pc : s.pc = pcAt base 0) (live : s.status = .Running) :
    Run base [(pcAt base 1, [])] (spilled s) (framed base s) := by
  have pcS : (spilled s).pc = pcAt base 1 := by
    rw [spilled_pc, pc]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  have effect : (program base).evalInst instructions[1]! (spilled s) = framed base s := by
    rw [set_frame, spilled_sp]
    have next : (spilled s).pc + 4#64 = pcAt base 2 := by
      rw [pcS]
      simp only [pcAt, BitVec.add_assoc]
      rfl
    change (((spilled s).writeReg64 .x29 (frameBase s)).setPC ((spilled s).pc + 4#64)) = _
    rw [next]
    rfl
  have imageS : ImageLoaded base (spilled s).mem := by rwa [spilled_mem]
  have liveS : (spilled s).status = .Running := by rwa [spilled_live]
  have got := single imageS 1 liveS pcS effect
  simpa only [pcS, accessAt] using got

theorem enter_frame {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (framedImage : ImageLoaded base (frameMemory s))
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (frameBase s) 8 = true)
    (w1 : s.mem.canWrite (frameBase s + 8#64) 8 = true)
    (pc : s.pc = pcAt base 0) (live : s.status = .Running) :
    Run base (frameEvents base s) s (framed base s) :=
  (spill_event image aligned w0 w1 pc live).trans (frame_pointer_event framedImage pc live)

end Libp2p.ByteComparison.ARM64
