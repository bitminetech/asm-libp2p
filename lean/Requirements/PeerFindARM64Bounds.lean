import Requirements.PeerFindARM64Boundary

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event DataAccess AccessFits)

def InBounds (s : State) (extent : Nat) (a : DataAccess) : Prop :=
  AccessFits ⟨below (frame s),176⟩ a ∨
    if a.write then AccessFits ⟨s.readReg64 output,8⟩ a
    else AccessFits ⟨s.readReg64 .x0,extent⟩ a ∨ AccessFits ⟨s.readReg64 .x1,48⟩ a ∨
      AccessFits ⟨s.readReg64 inputLength,8⟩ a

def Confined (s : State) (extent : Nat) (events : List Event) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e.2, InBounds s extent a

end Libp2p.PeerFind.ARM64
