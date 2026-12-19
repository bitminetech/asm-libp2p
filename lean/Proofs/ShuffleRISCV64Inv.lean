import Proofs.ShuffleRISCV64Go

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}
theorem keepText (h : Text b d s) (same : TextFrame b s t) : Text b d t := by
  refine ⟨h.span,?_,h.wrapperAligned,h.wrapperRAM,?_,h.drawAligned⟩
  · intro i hi
    refine Eq.trans ?_ (h.code i hi)
    unfold Arm64.Memory.read8
    rw [same i hi]
  · exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ same).trans h.wrapperExec


theorem preserved.trans (h : preserved s t) (k : preserved t v) : preserved s v :=
  ⟨k.1.trans h.1,fun i hi => (k.2 i hi).trans (h.2 i hi)⟩

structure Inv (b : Word) (d r f : Relocation) (s : CPU) (m : Machine) (t : CPU) (a : Machine) : Prop where
  stable : Delta (buffers b d r f s).Writes s.mem t.mem
  sp : t.reg 2 = (buffers b d r f s).sp
  nv : preserved s t
  slots : Slots (buffers b d r f s) t.mem
  link : t.mem.read64 ((buffers b d r f s).sp + 40) = s.reg 1
  view : StateAgrees a t
  system : SystemRegistersAgree m a

theorem Entry.text (e : Entry b d r f s m) (dlt : Delta (buffers b d r f s).Writes s.mem t.mem) :
    Text b d t := by
  have aligned := e.belowAligned
  exact keepText ⟨e.valid.wrapper,e.code,e.wrapperAligned,e.wrapperRAM,e.wrapperExec,by omega⟩
    (show TextFrame b s t from dlt.outer e.valid)

theorem Inv.tested (e : Entry b d r f s m) (h : Inv b d r f s m t a)
    (atPC : t.pc = b+20) :
    ∃ v c, Segment b d (buffers b d r f s).fixed 8 t a 10 v c ∧
      Inv b d r f s m v c ∧ v.mem = t.mem ∧ v.reg 6 = t.reg 6 ∧
      v.pc = b+(if (t.reg 6).toNat ≤ 1 then 74 else 26) := by
  obtain ⟨v,c,run,ip,mem,stack,rem,keep⟩ := test (q := (buffers b d r f s)) atPC
    (e.board.of_system h.system) h.view (e.text (t := t) h.stable)
  refine ⟨v,c,run,⟨?_,stack.trans h.sp,h.nv.trans keep,?_,?_,(run.view h.view),h.system.trans run.system⟩,mem,rem,ip⟩
  · rw [mem];exact h.stable
  · rw [mem];exact h.slots
  · rw [mem];exact h.link

end Libp2p.Shuffle.RISCV64
