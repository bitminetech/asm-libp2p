import Proofs.ScoreDecayRISCV64Safe
noncomputable section
namespace Libp2p.ScoreDecay.RISCV64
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
variable {v w : Store} {m n : Machine}


theorem publicTrace : PublicTraceClaim := by
  intro c p p' s t e f
  obtain ⟨x,left,_⟩ := verified e
  obtain ⟨y,right,_⟩ := verified f
  refine ⟨x,y,left,right,?_⟩
  intro k _ j _ w u m f' g h l
  obtain ⟨_,_,_,_,same⟩ := Decay.RISCV64.equal.publicTrace _ _ _ _ _ h.entry l.entry
    (h.counter.trans l.counter.symm) (h.factor.trans l.factor.symm) (h.threshold.trans l.threshold.symm)
  exact same

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro c p s e
    obtain ⟨t,run,_,_,foot,_⟩ := verified e
    exact ⟨t,run,foot,fun k hk => (safe c p k hk).1,Decay.RISCV64.equal⟩
  have eff : EffectsClaim := by
    intro c p s e
    obtain ⟨t,run,_,abi,foot,_⟩ := verified e
    exact ⟨t,run,abi,foot⟩
  have ref : ReferenceClaim := by
    intro c p s e
    obtain ⟨t,run,status,_,foot,snap⟩ := verified e
    exact ⟨t,run,status,snap,foot⟩
  refine ⟨ref,?_,mem,?_,⟨mem,eff⟩,publicTrace,⟨ref,eff⟩,
    ⟨timing,Decay.RISCV64.equal.timing,publicTrace⟩,eff⟩
  · intro c p s e
    obtain ⟨t,run,_,abi,_⟩ := verified e
    exact ⟨t,run,abi⟩
  · intro c p s e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,(routePlan c.q).2,fun k hk => (safe c p k hk).2,
      fun _ other => unique (piece:=Piece c p) (op:=decay) (q:=c.q) deterministic other run⟩


end Libp2p.ScoreDecay.RISCV64
