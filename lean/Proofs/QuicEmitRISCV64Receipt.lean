import Models.QuicEmitRISCV64Loan
import Proofs.QuicEmitRISCV64Space
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem sameLoad {p : Mapping} {s t : Machine} (h : t.mem = s.mem) (x : Word) :
    ChunkTake.RISCV64.loadWord p t x = ChunkTake.RISCV64.loadWord p s x :=
  congrFun (ChunkTake.RISCV64.sameRead p h) x

theorem reservedOffset (p : Mapping) (s : Machine) (c : QEvent.RISCV64.Call)
    (entry : QEvent.RISCV64.Entry c p s) (fit : c.request.enough) :
    ChunkTake.RISCV64.loadWord p (QEvent.RISCV64.resultState c p s) c.output =
      word c.request.offset := by
  unfold QEvent.RISCV64.resultState QEvent.reference
  rw [if_pos fit]
  exact MplexHeader.RISCV64.mapped_saved_word p _ _ _ (entry.boundary.contiguous _ fit .output)

theorem received {p : Mapping} {s t : Machine} {P : Word → Prop} {v : Invocation}
    (child : Child p v s t) (loan : Borrowed p P v s)
    (mem : ResultMemory p v s t) :
    reply v ((ChunkTake.RISCV64.loadWord p) t) ((third v).getD 0) := by
  obtain ⟨args,entry,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with
  | reset | consume => trivial

  | reserve val =>
    intro fits
    rw [sameLoad mem]
    exact reservedOffset p s _ entry fits
  | handle =>
    have tag := loan.2.2
    exact mem.1.trans (congrArg (StreamHandle.expected q.pick) tag)
  | room hd =>
    have eq : t.mem = (patchWord s (p.physical a.args)
        (ShellRoom.RISCV64.resultWord p s (a.events q))).mem := mem
    have header : ShellRoom.RISCV64.header p s (a.events q) = hd := entry.2
    change ChunkTake.RISCV64.loadWord p t a.args = QRoom.reference hd
    rw [sameLoad eq]
    exact (MplexHeader.RISCV64.mapped_saved_word _ _ _ _ loan.2).trans
      (congrArg ShellRoom.reference header)

end Libp2p.QuicEmit.RISCV64
