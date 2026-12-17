import Models.ShellCloseARM64WindowsTrace
namespace Libp2p.ShellClose.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

structure Platform (b : Word) (s : State) : Prop where
  code : ShellWsaEnd.ARM64.HasImage (startBase b) s.mem
  extent : (startBase b).toNat + 60 ≤ 2^64
  reserve : 32 ≤ (frame s).toNat
  outside : ∀ j : Fin 15, b+152 ≠ startBase b+word (4*j.val)
  apiCode : s.mem.canExec (ShellWsaEnd.ARM64.api (startBase b)) 12 = true
  apiAligned : (ShellWsaEnd.ARM64.api (startBase b)).toNat % 4 = 0
  apiExtent : (ShellWsaEnd.ARM64.api (startBase b)).toNat + 12 ≤ 2^64
  scratch : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s-32+word i) 8 = true ∧
    s.mem.canWrite (frame s-32+word i) 8 = true
  separate : ∀ p, owned s p → ¬Contains (startBase b) 60 p ∧
    ¬Contains (ShellWsaEnd.ARM64.api (startBase b)) 12 p
  independent : ∀ p, native s p → ¬body s p

end Libp2p.ShellClose.ARM64.Windows
