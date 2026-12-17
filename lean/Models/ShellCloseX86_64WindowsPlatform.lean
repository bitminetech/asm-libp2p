import Models.ShellCloseX86_64WindowsTrace
namespace Libp2p.ShellClose.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

structure Platform (r : Rights) (b : Word) (s : Cpu) : Prop where
  codeImage : ShellWsaEnd.X86_64.ImageLoaded (startBase b) s.mem
  code : ShellWsaEnd.X86_64.CodeRights r (startBase b)
  targets : ∀ i ∈ ShellWsaEnd.X86_64.offsets, canonical (startBase b+word i) = true
  extent : (startBase b).toNat + ShellWsaEnd.X86_64.image.length ≤ 2^64
  apiCode : r.execute (ShellWsaEnd.X86_64.api (startBase b)) 6
  apiTarget : canonical (ShellWsaEnd.X86_64.api (startBase b)) = true
  reserve : 48 ≤ (link s).toNat
  outside : ∀ off ∈ ShellWsaEnd.X86_64.offsets, startBase b + word off ≠ b+162
  scratch : r.read (link s-40-8) 8 ∧ r.write (link s-40-8) 8 ∧ r.write (link s-40) 32
  separate : ∀ p, owned s p → ¬Region (startBase b) ShellWsaEnd.X86_64.image.length p ∧
    ¬Region (ShellWsaEnd.X86_64.api (startBase b)) 6 p
  independent : ∀ p, native s p → ¬body s p

end Libp2p.ShellClose.X86_64.Windows
