import Models.MplexHeaderARM64
import Models.MplexHeaderX86_64
import Models.MplexHeaderRISCV64

namespace Libp2p.PBVarint

/-- The assembly names the paired varint writer's entry twice. -/
def arm64Image := MplexHeader.ARM64.words
def x86Image := MplexHeader.X86_64.image
def riscvImage := MplexHeader.RISCV64.image

/-- The full-width shift used before the caller stores the type-0 tag word. -/
def callerKey (rawField : BitVec 64) : BitVec 64 := rawField <<< 3

end Libp2p.PBVarint
