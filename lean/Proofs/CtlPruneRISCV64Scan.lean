import Proofs.CtlPruneRISCV64Decoder
noncomputable section

namespace Libp2p.CtlPrune.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

variable {p : Mapping} {c : Call} {s t u : Machine} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}


theorem extend (h : Stable p s t) (z : PbNext.RISCV64.Reach p t u) : Stable p s u := by
  refine ⟨?_,z.tags.trans h.tags,z.effects.trans h.effects,z.cycles.trans h.cycles,
    z.choices.trans h.choices,h.ordinary.trans z.ordinary,?_,?_⟩
  · intro i hi fc ms
    have smaller : PbNext.RISCV64.volatile i = false := by
      cases i <;> first | rfl | contradiction
    exact (z.registers _ smaller).trans (h.registers _ hi fc ms)
  · rw [z.registers .fcsr rfl,z.registers .mstatus rfl];exact h.control
  · intro init i
    obtain ⟨v,known⟩ := h.initialized init i
    exact Option.isSome_iff_exists.mp (z.initialized _ (by rw [known]; rfl))

theorem sameView (p : Mapping) (eq : t.mem = u.mem) : view p t = view p u := by
  unfold view
  apply congrArg Arm64.Memory.ofFn
  funext x
  simp only [Placement.view,eq]

theorem scan (e : Boundary c p s) (h : Ready c p s t pos f)
    (fit : pos ≤ c.a.q.input.length) {xs : List PbNext.Label}
    (sch : PbNext.Schedule (next c.a.q pos) xs) :
    ∃ u, ScanRun c p pos t u xs ∧ Decoded c p s u pos f := by
  have data := decoderFields (n:=pos) h.fresh h.offset h.length
  rw [← show loadWord p t = (view p t).read64 from funext (readView _ _)] at data
  have entry := e.scanEnvironment pos fit t h.stable h.frame h.pc h.sp h.link h.src h.io
    (validNext e.geometry.input fit) data
  obtain ⟨u,run,steps,abi,pc,_,post,_⟩ := PbNext.RISCV64.execute entry sch
  have frame := parserFrame (u:=u) e h post
  have effect : (view p u) = PbNext.layout Arm64.Memory.write64 (view p t) c.io (answer c pos) := by
    rw [sameView p post]
    simp only [PbNext.RISCV64.result,Call.scan,PbNext.layout,answer,
      show PbNext.RISCV64.storeWord p = storeWord p from rfl,writeView e]
  obtain ⟨saved,fresh,reply⟩ := parserMemory (u:=u) e h effect
  exact ⟨u,⟨entry,sch,run,steps⟩,⟨⟨⟨extend h.stable abi,frame,saved⟩,pc,
    (abi.registers .x2 rfl).trans h.sp⟩,fresh,reply⟩⟩

end Libp2p.CtlPrune.RISCV64
