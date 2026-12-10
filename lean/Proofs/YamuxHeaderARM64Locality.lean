import Proofs.YamuxHeaderARM64Invocation
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.YamuxHeader.ARM64
open Arm64

/-- The peer-store operation and generic memory lemmas are shared with the
    varint-length schedule, rather than defining another concurrent machine. -/
abbrev patchState := Libp2p.VarintLength.ARM64.patchState

theorem reverse_flags_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.dataProc1 .W32 .REV16 .x10 .x10) (patchState s a b) =
      patchState ((program base).evalInst (.dataProc1 .W32 .REV16 .x10 .x10) s) a b := rfl

theorem reverse_id_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.dataProc1 .W32 .REV .x11 .x11) (patchState s a b) =
      patchState ((program base).evalInst (.dataProc1 .W32 .REV .x11 .x11) s) a b := rfl

theorem reverse_length_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.dataProc1 .W32 .REV .x12 .x12) (patchState s a b) =
      patchState ((program base).evalInst (.dataProc1 .W32 .REV .x12 .x12) s) a b := rfl

theorem status_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) (patchState s a b) =
      patchState ((program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s) a b := rfl

theorem return_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8) :
    (program base).evalInst (.ret .lr) (patchState s a b) =
      patchState ((program base).evalInst (.ret .lr) s) a b := rfl

end Libp2p.YamuxHeader.ARM64
