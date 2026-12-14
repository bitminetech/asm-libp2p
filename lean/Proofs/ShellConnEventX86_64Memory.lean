import Proofs.ShellConnEventX86_64Segments
import Proofs.ShellConnEventReference
import Requirements.ShellConnEventX86_64Equal

namespace Libp2p.ShellConnEvent.X86_64
open X86
open Libp2p.VarintPut.X86_64 (Region)
open Libp2p.ShellAddress.X86_64 (widened)
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false

theorem target_inside {q : Request} {s p a : Val} (valid : Valid q) (ok : Fits q)
    (target : Target s q p) (inside : Region p 8 a) : Region s q.extent a := by
  obtain ⟨off,h,rfl⟩ := bounded valid ok target
  obtain ⟨j,hj,rfl⟩ := inside
  exact ⟨off+j,by omega,by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

structure Ready (base : Val) (s : Cpu) (m : Mem) : Prop where
  code : ImageLoaded base m
  link : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp

theorem Ready.patch {rights : Rights} {base : Val} {s : Cpu} {q : Request} {m : Mem} {p : Val}
    (ready : Ready base s m) (entry : Boundary rights base s q) (ok : Fits q)
    (target : Target s.regs.rdi q p) (v : Val) : Ready base s (m.writeSize .q p v) := by
  have separate (a : Val) (hit : Region p 8 a) := entry.separate a (target_inside entry.valid ok target hit)
  constructor
  · unfold ImageLoaded
    rw [← ready.code]
    unfold memoryImage
    apply List.map_congr_left
    intro i inside
    apply congrArg UInt8.ofBitVec
    apply patchOutside
    exact fun overlaps => (separate _ overlaps).1 ⟨i,List.mem_range.mp inside,rfl⟩
  · rw [← ready.link]
    apply Mem.readN_congr _ _ _ 8
    intro i hi
    exact patchOutside _ _ _ _ (fun overlaps => (separate _ overlaps).2.2 ⟨i,hi,rfl⟩)

end Libp2p.ShellConnEvent.X86_64
