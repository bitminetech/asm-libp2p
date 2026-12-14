import Proofs.KeepOutboundARM64Identity

namespace Libp2p.KeepOutbound.ARM64
open Arm64
def scalar : Instr → Bool
  | .stp .W64 _ _ _ | .ldp .W64 false _ _ _ | .ldr .W64 .X64 false _ _ | .str .X64 _ _
  | .ldr .W32 .W32 false _ _ | .str .W32 _ _
  | .logicalShift .W64 .ORR _ _ _ .LSL _ | .cbz .W64 _ _ _
  | .condSelect .W64 .CSEL _ _ _ .CC | .bCond .CS _ | .b _
  | .addSubShift .W64 _ _ _ _ .LSL _ | .addSubImm .W64 _ _ _ _ false
  | .logicalImm .W64 .AND _ _ _ | .dataProc3 .W64 .MADD _ _ _ _
  | .moveWide .W64 .MOVZ _ _ _ | .bl _ | .ret _ => true
  | _ => false


theorem Located.scalarInst {base pc : Address} {inst : Instr} (h : Located base pc inst) : scalar inst = true := by
  rcases h with ⟨i,_,rfl⟩ | ⟨_,_,j,rfl⟩
  · exact (by decide +kernel : ∀ i : Fin words.length, scalar instructions[i.val]! = true) i
  · revert j; decide +kernel

end Libp2p.KeepOutbound.ARM64
