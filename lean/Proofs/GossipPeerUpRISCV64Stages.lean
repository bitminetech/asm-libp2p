import Proofs.GossipPeerUpRISCV64Ranges
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



open SeenFind (AtByte)


theorem locatedRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (located c p s) := by
  have d0 := Delta.refl p c.rest (spills c p s)
  have d1 := Delta.set e d0 (peerWrite e 168 (by decide) (by decide))
    (fun _ h => .inr (.inl (peerPart e 168 (by decide) h))) 0
  have d2 := Delta.set e d1 (peerWrite e 176 (by decide) (by decide))
    (fun _ h => .inr (.inl (peerPart e 176 (by decide) h))) 0
  exact packet e d2 48 (by decide) (by decide) (by decide) (ring c.q)

theorem wipeRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (wipeMem c p s) := by
  have d := packet e (locatedRest e) 56 (by decide) (by decide) (by decide) (word (bytes c.q))
  have d := packet e d 64 (by decide) (by decide) (by decide) 0
  exact packet e d 72 (by decide) (by decide) (by decide) (word (bytes c.q))

theorem nextLive (e : Boundary c p s) {i : Fin 66} (h : Stable p s t)
    (d : Delta p c.rest (spills c p s) t) (pc : t.regs.get? .PC = some (sitePC c.base i)) :
    Live c p s t i := ⟨h,keepImage e (ownedChange e d) (fun _ h => h),pc⟩

end Libp2p.GossipPeerUp.RISCV64
