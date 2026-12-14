import Proofs.QEvDropX86_64Schedule
import Proofs.QEvDropX86_64Effects

namespace Libp2p.QEvDrop.X86_64

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s records accepted e
    obtain ⟨t, run, _, result⟩ := serial e
    exact ⟨t,run,result,retained_wellFormed records accepted e.valid⟩
  · intro base s records accepted e
    obtain ⟨t, run, abi, _⟩ := serial e
    exact ⟨t,run,abi⟩
  · intro base s records accepted e
    obtain ⟨t, run, _, result⟩ := serial e
    exact ⟨t,run,allowed e,result⟩
  · exact terminationClaim
  · exact concurrencyClaim
  · intro base s t left right accepted first second queue input stack widths
    obtain ⟨u, run, _⟩ := serial first
    obtain ⟨v, other, _⟩ := serial second
    exact ⟨u,v,run,other,trace_depends_on_lengths queue input stack widths⟩
  · intro base s records accepted e
    obtain ⟨t, run, _, result⟩ := serial e
    exact ⟨t,run,result,congrArg Prod.snd (keptRun run)⟩
  · exact ⟨by decide +kernel, by decide +kernel, terminationClaim⟩
  · intro base s records accepted e
    obtain ⟨t, run, abi, _⟩ := serial e
    exact ⟨t,run,abi.2.2.1,congrArg Prod.snd (keptRun run)⟩

#print axioms equal

end Libp2p.QEvDrop.X86_64
