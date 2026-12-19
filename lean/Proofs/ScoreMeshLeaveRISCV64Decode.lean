import Proofs.ScoreMeshLeaveRISCV64Decode0
import Proofs.ScoreMeshLeaveRISCV64Decode1
import Proofs.ScoreMeshLeaveRISCV64Decode2
import Proofs.ScoreMeshLeaveRISCV64Decode3
import Proofs.ScoreMeshLeaveRISCV64Decode4
import Proofs.ScoreMeshLeaveRISCV64Decode5
import Proofs.ScoreMeshLeaveRISCV64Decode6
import Proofs.ScoreMeshLeaveRISCV64Decode7
import Proofs.ScoreMeshLeaveRISCV64Decode8
import Proofs.ScoreMeshLeaveRISCV64Decode9
import Models.ScoreMeshLeaveRISCV64
import Proofs.RISCV64LinuxRAM

namespace Libp2p.ScoreMeshLeave.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.YamuxHeader.RISCV64 (encodingAt decodeAt)

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_with_extensions (m : Machine)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
 {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_append] at member
  rcases member with h | h | h | h | h | h | h | h | h | h
  · exact decodeChunk0 m _compressed landingPads h
  · exact decodeChunk1 m _compressed landingPads h
  · exact decodeChunk2 m _compressed landingPads h
  · exact decodeChunk3 m _compressed landingPads h
  · exact decodeChunk4 m _compressed landingPads h
  · exact decodeChunk5 m _compressed landingPads h
  · exact decodeChunk6 m _compressed landingPads h
  · exact decodeChunk7 m _compressed landingPads h
  · exact decodeChunk8 m _compressed landingPads csrs h
  · exact decodeChunk9 m _compressed landingPads csrs h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 80000000 in
private theorem encoding_at {site : Site} (member : site ∈ sites) :
    encodingAt image site.offset = some site.encoding := by
  simp only [sites, sites0, sites1, sites2, sites3, sites4, sites5, sites6, sites7, sites8, sites9, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Sail decodes the exact candidate bytes when the relevant extensions hold. -/
theorem decode_image (bytes : List (BitVec 8)) (m : Machine) (same : bytes = image)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (csrs : (currentlyEnabled .Ext_Zicsr).run m = .ok true m)
 {site : Site}
    (member : site ∈ sites) :
    decodeAt bytes site.offset m = some (site.encoding.width, .ok site.instr m) := by
  unfold decodeAt
  rw [same, encoding_at member]
  simp [decoded_with_extensions m _compressed landingPads csrs member]

/-- Every decoded compressed site expands to the corresponding scalar instruction. -/
theorem scalar_at {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  simp only [sites, sites0, sites1, sites2, sites3, sites4, sites5, sites6, sites7, sites8, sites9, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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
  simp only [sites, sites0, sites1, sites2, sites3, sites4, sites5, sites6, sites7, sites8, sites9, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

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

end Libp2p.ScoreMeshLeave.RISCV64
