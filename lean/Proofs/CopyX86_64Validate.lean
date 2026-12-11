import Proofs.CopyX86_64Room

namespace Libp2p.Copy.X86_64

open X86

def readJob (s : Cpu) : WordJob :=
  let word (offset : Val) := s.mem.readSize .q (s.regs.rdi + offset)
  ⟨word 0, word 8, word 16, word 24, word 32, word 40⟩

def destinationSites (j : WordJob) : List Site :=
  [0, 1, 2] ++ if comparison .b j.stateExtent j.destinationOffset then [3, 4] else [3, 4, 5, 6, 7]

theorem validateDestination {base : Val} {s : Cpu}
    (image : ImageLoaded base s.mem) (live : s.ms = none) (pc : s.rip = sitePC base 0)
    (jump : canonical (sitePC base 50) = true) :
    let j := readJob s
    let room := machineRoom j.destinationOffset j.count j.stateExtent
    ∃ t, Run base (destinationSites j) s t ∧ t.rip = sitePC base (if room then 8 else 50) ∧
      t.mem = s.mem ∧ t.ms = none ∧
      t.regs = ((s.regs.set .r10 j.count).set .r11 j.destinationOffset).set .rax
        (if comparison .b j.stateExtent j.destinationOffset then j.stateExtent
          else j.stateExtent - j.destinationOffset) := by
  dsimp only
  obtain ⟨a, load, atCheck, aLive, aMem, aRegs⟩ := readDestination image live pc
  obtain ⟨t, check, endPC, tLive, tMem, tRegs⟩ :=
    checkRoom .destination (aMem ▸ image) aLive atCheck jump
  rw [aRegs] at check endPC tRegs
  change Run base (if comparison .b (readJob s).stateExtent (readJob s).destinationOffset
       then [3, 4] else [3, 4, 5, 6, 7]) a t at check
  refine ⟨t, load.trans check, endPC, tMem.trans aMem, tLive, ?_⟩
  rw [tRegs]
  let j := readJob s
  let r := (s.regs.set .r10 j.count).set .r11 j.destinationOffset
  change (if comparison .b j.stateExtent j.destinationOffset then r.set .rax j.stateExtent
      else (r.set .rax j.stateExtent).set .rax (j.stateExtent - j.destinationOffset)) =
    r.set .rax (if comparison .b j.stateExtent j.destinationOffset then j.stateExtent
      else j.stateExtent - j.destinationOffset)
  cases comparison .b j.stateExtent j.destinationOffset <;> rfl

end Libp2p.Copy.X86_64
