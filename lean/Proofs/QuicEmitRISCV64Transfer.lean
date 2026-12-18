import Proofs.ShellPollSetRISCV64RAM
import Proofs.QuicEmitRISCV64Reserve
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {p : Mapping} {P : Word → Prop} {m : Machine}

theorem privateOf {b : Word}
    (within : ∀ j < 8, P (b+word j))
    (linear : ∀ j < 8, p.physical (b+word j) = p.physical b+word j) :
    Private p P b := by
  intro m v x hx
  exact ShellPollSet.RISCV64.patchWord_outside m (p.physical b) v x
    fun j hj eq => hx _ (within j hj) (eq.trans (linear j hj).symm)

theorem handleAgreement (c : StreamHandle.RISCV64.Call) (s t : Machine)
    (h : Agree p P m s) (out : MplexHeader.RISCV64.Outside p s t [c.frame,c.out])
    (stack : ∀ a, c.frame.Contains a → P a) (resultSlot : ∀ a, c.out.Contains a → P a) :
    Agree p P m t := by
  intro x hx
  refine (out x ?_).trans (h x hx)
  rintro r hr ⟨a,mem,eq⟩
  rcases List.mem_cons.mp hr with rfl | more
  · exact hx a (stack a mem) eq.symm
  have := List.mem_singleton.mp more
  subst r
  exact hx a (resultSlot a mem) eq.symm

theorem takeAgreement (s : Machine) (a : Addresses) (c : ChunkTake.RISCV64.Call)
    (state : c.state = a.state) (input : c.input = a.args)
    (h : Agree p P m s) (localSpill : Private p P (c.frame))
    (bytes : ∀ j < (ChunkTake.count c.q).toNat,
      (fun t => (p.view t).byteAt) m (ChunkTake.source a.state c.q + word j) =
      (fun t => (p.view t).byteAt) s (ChunkTake.source a.state c.q + word j)) :
    Agree p P ((writer p a).consume m (c.output) c.q) (ChunkTake.RISCV64.result c p s) := by
  have spills : Agree p P m (ChunkTake.RISCV64.spills c p s) := h.localStore localSpill _
  unfold ChunkTake.RISCV64.result
  rw [state,input]
  exact Agree.consume a _ _ spills bytes id fun ht => ht

end Libp2p.QuicEmit.RISCV64
