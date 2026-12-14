import Proofs.PeerFindX86_64WrapperBounds
import Proofs.PeerFindX86_64Concurrency

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

theorem termination : TerminationClaim := by
  intro base s extent table id es b
  obtain ⟨t,events,run,trace,_,abi,_⟩ := serial b
  exact ⟨t,events,run,run.execution,abi.1,abi.2.1,trace.bound⟩

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro base s extent table id es b
    obtain ⟨t,events,run,_,result,_,_⟩ := serial b
    exact ⟨t,events,run,result⟩
  abi := by
    intro base s extent table id es b
    obtain ⟨t,events,run,_,_,abi,_⟩ := serial b
    exact ⟨t,events,run,abi⟩
  memorySafety := by
    intro base s extent table id es b
    obtain ⟨t,events,run,trace,_,_,away⟩ := serial b
    exact ⟨t,events,run,trace.confined b,away,b.stackValid,away.inputs b⟩
  termination := termination
  concurrency := concurrency
  publicTrace := publicTrace
  disclosure := by
    intro base s extent table id es b
    obtain ⟨t,events,run,_,result,abi,away⟩ := serial b
    exact ⟨t,events,run,result,abi,away⟩
  timing := ⟨by decide +kernel, by decide +kernel, by decide +kernel, termination⟩
  effects := by
    intro base s extent table id es b
    obtain ⟨t,events,run,_,_,⟨_,live,_,_,_,_,_,_,_,env⟩,away⟩ := serial b
    exact ⟨t,events,run,env,live,away⟩

#print axioms equal

end Libp2p.PeerFind.X86_64
