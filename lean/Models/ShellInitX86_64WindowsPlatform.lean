import Models.ShellInitX86_64WindowsTrace
namespace Libp2p.ShellInit.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

structure Platform (r : Rights) (b : Word) (s : Cpu) : Prop where
  codeImage : ShellWsaStart.X86_64.ImageLoaded (startBase b) s.mem
  code : ShellWsaStart.X86_64.CodeRights r (startBase b)
  targets : ∀ i ∈ ShellWsaStart.X86_64.offsets, canonical (startBase b+word i) = true
  extent : (startBase b).toNat + ShellWsaStart.X86_64.image.length ≤ 2^64
  apiCode : r.execute (ShellWsaStart.X86_64.api (startBase b)) 6
  apiTarget : canonical (ShellWsaStart.X86_64.api (startBase b)) = true
  reserve : 464 ≤ (link s).toNat
  outside : ∀ off ∈ ShellWsaStart.X86_64.offsets, startBase b + word off ≠ b+166
  scratch : r.read (link s-456-8) 8 ∧ r.write (link s-456-8) 8 ∧ r.write (link s-456) 32 ∧
    r.write (link s-456+32) 408
  separate : ∀ p, owned s p → ¬Region (startBase b) ShellWsaStart.X86_64.image.length p ∧
    ¬Region (ShellWsaStart.X86_64.api (startBase b)) 6 p
  independent : ∀ p, native s p → ¬body s p

end Libp2p.ShellInit.X86_64.Windows
