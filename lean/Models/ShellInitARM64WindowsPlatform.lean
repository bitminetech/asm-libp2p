import Models.ShellInitARM64WindowsTrace
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

structure Platform (b : Word) (s : State) : Prop where
  code : ShellWsaStart.ARM64.HasImage (startBase b) s.mem
  extent : (startBase b).toNat + 72 ≤ 2^64
  reserve : 448 ≤ (frame s).toNat
  outside : ∀ j : Fin 18, b+164 ≠ startBase b+word (4*j.val)
  apiCode : s.mem.canExec (ShellWsaStart.ARM64.api (startBase b)) 12 = true
  apiAligned : (ShellWsaStart.ARM64.api (startBase b)).toNat % 4 = 0
  apiExtent : (ShellWsaStart.ARM64.api (startBase b)).toNat + 12 ≤ 2^64
  scratch : ∀ i, i+8 ≤ 32 → s.mem.canRead (frame s-32+word i) 8 = true ∧
    s.mem.canWrite (frame s-32+word i) 8 = true
  data : s.mem.canWrite (frame s-32-416) 408 = true
  separate : ∀ p, owned s p → ¬Contains (startBase b) 72 p ∧
    ¬Contains (ShellWsaStart.ARM64.api (startBase b)) 12 p
  independent : ∀ p, native s p → ¬body s p

end Libp2p.ShellInit.ARM64.Windows
