import Proofs.CheckEventRISCV64Decode0
import Proofs.CheckEventRISCV64Decode1
import Proofs.CheckEventRISCV64Decode2
import Proofs.CheckEventRISCV64Decode3
import Proofs.CheckEventRISCV64Decode4
import Proofs.CheckEventRISCV64Decode5
import Proofs.CheckEventRISCV64Decode6
import Proofs.CheckEventRISCV64Decode7
import Proofs.CheckEventRISCV64Decoder
import Proofs.RISCV64LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
namespace Libp2p.CheckEvent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.YamuxHeader.RISCV64 (encodingAt decodeAt)

theorem decoded_with_extensions (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [blocks, List.mem_append, or_assoc] at member
  rcases member with h | h | h | h | h | h | h | h
  · exact decoded0 m _compressed landingPads _multiplyEnabled _multiplyOnly h
  · exact decoded1 m _compressed landingPads _multiplyEnabled _multiplyOnly h
  · exact decoded2 m _compressed landingPads _multiplyEnabled _multiplyOnly h
  · exact decoded3 m _compressed landingPads _multiplyEnabled _multiplyOnly h
  · exact decoded4 m _compressed landingPads _multiplyEnabled _multiplyOnly h
  · exact decoded5 m _compressed landingPads _multiplyEnabled _multiplyOnly h
  · exact decoded6 m _compressed landingPads _multiplyEnabled _multiplyOnly h
  · exact decoded7 m _compressed landingPads _multiplyEnabled _multiplyOnly h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 300000000 in
private theorem encoding_at {site : Site} (member : site ∈ sites) :
    encodingAt image site.offset = some site.encoding := by
  have linked : sites.all (fun v => decide (encodingAt image v.offset = some v.encoding)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp linked site member)

/-- Sail decodes the exact candidate bytes when the relevant extensions hold. -/
theorem decode_image (bytes : List (BitVec 8)) (m : Machine) (same : bytes = image)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (_multiplyEnabled : (currentlyEnabled .Ext_M).run m = .ok true m)
    {subset : Bool} (_multiplyOnly : (currentlyEnabled .Ext_Zmmul).run m = .ok subset m)
    {site : Site}
    (member : site ∈ sites) :
    decodeAt bytes site.offset m = some (site.encoding.width, .ok site.instr m) := by
  unfold decodeAt
  rw [same, encoding_at member]
  simp [decoded_with_extensions m _compressed landingPads _multiplyEnabled _multiplyOnly member]

/-- Every decoded compressed site expands to the corresponding scalar instruction. -/
theorem scalar_at {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  simp only [blocks, List.mem_append, or_assoc] at member
  rcases member with h | h | h | h | h | h | h | h
  · exact (direct0 h).1
  · exact (direct1 h).1
  · exact (direct2 h).1
  · exact (direct3 h).1
  · exact (direct4 h).1
  · exact (direct5 h).1
  · exact (direct6 h).1
  · exact (direct7 h).1

private theorem run_read (m : Machine) (r : Register) (v : RegisterType r)
    (h : m.regs.get? r = some v) :
    (LeanRV64D.readReg r).run m = .ok v m := by
  unfold LeanRV64D.readReg PreSail.readReg
  rw [run_bind]
  have hg : (get : SailM Machine).run m = .ok m m := rfl
  rw [hg]
  simp only
  rw [h]
  rfl

private theorem execute_scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [blocks, List.mem_append, or_assoc] at member
  rcases member with h | h | h | h | h | h | h | h
  · exact (direct0 h).2
  · exact (direct1 h).2
  · exact (direct2 h).2
  · exact (direct3 h).2
  · exact (direct4 h).2
  · exact (direct5 h).2
  · exact (direct6 h).2
  · exact (direct7 h).2

private theorem read_put (m : Machine) (r : Register) (v : RegisterType r) :
    (put m r v).regs.get? r = some v := Discv5.RISCV64.LinuxRAM.read_put m r v

private theorem run_tick (s : Machine) (pc : BitVec 64) (known : s.regs.get? .nextPC = some pc) :
    (tick_pc ()).run s = .ok () (put s .PC pc) := by
  simp only [tick_pc, run_bind, run_read _ .nextPC _ known]
  have write : (LeanRV64D.writeReg .PC pc).run s = .ok () (put s .PC pc) := rfl
  rw [write]
  simp only
  rw [run_read _ .PC _ (read_put s .PC pc)]
  rfl

/-- A decoded site retires with its actual instruction width. -/
theorem retire_site {s updated : Machine} {site : Site} (member : site ∈ sites)
    (current target : BitVec 64) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  have next (pc : BitVec 64) : (set_next_pc pc).run s = .ok () (put s .nextPC pc) := rfl
  simp only [retireDecoded, run_bind, readPC, next, execute_scalar_of_site member,
    effect, run_tick _ _ atNext, run_pure]

end Libp2p.CheckEvent.RISCV64
