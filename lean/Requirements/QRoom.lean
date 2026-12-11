import Reference.QRoom
import Requirements.ShellRoomARM64Equal
import Requirements.ShellRoomX86_64Equal
import Requirements.ShellRoomRISCV64Equal

namespace Libp2p.QRoom

/-- All three event-list reader images and entry/trace semantics are exactly
those of the independently checked ByteList room implementation.
The additional capacity claim is specific to the embedded QUIC list. -/
def forEvents (byteList : Discv5.Baseline.Requirements) : Discv5.Baseline.Requirements :=
  { byteList with reference := byteList.reference ∧ CapacityClaim }

def ARM64.requirements : Discv5.Baseline.Requirements :=
  forEvents ShellRoom.ARM64.requirements

def X86_64.requirements : Discv5.Baseline.Requirements :=
  forEvents ShellRoom.X86_64.requirements

def RISCV64.requirements : Discv5.Baseline.Requirements :=
  forEvents ShellRoom.RISCV64.requirements

end Libp2p.QRoom
