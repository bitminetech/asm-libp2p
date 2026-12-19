import Proofs.ShuffleX86_64Unique
import Proofs.ShuffleDisclosure
import Proofs.ShuffleX86_64Covered
import X86.Theorems

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r f : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : Cpu}

theorem consequence (e : Entry b d r f s) (run : Run b d r f s t) :
    RandomBelow.X86_64.ABI s t := by
  obtain ⟨v,other,_,_,abi⟩ := verified e
  obtain rfl := run.unique other
  exact abi

theorem publicTrace : PublicTraceClaim := by
  refine ⟨RandomBelow.X86_64.publicTrace, fun _ _ _ _ _ _ h => ⟨h.layout,h.link⟩,?_⟩
  intro b d r f s u e g same ret disclosed
  let q := buffers b d r f s
  let q' := buffers b d r f u
  obtain ⟨stack,args,data,first,count,_⟩ := same
  change q.count = q'.count at count
  have plans (p k : Nat) : q.plan p k = q'.plan p k := by
    unfold q q' Layout.plan Layout.addr Layout.start
    rw [stack,args,data,first]
  refine ⟨?_,fun p k j => by rw [plans p k],?_⟩
  · unfold Disclosed at disclosed
    change ∀ i, i < q.count → order (q.key (byteView s.mem)) (q.counter (byteView s.mem)) q.count i =
      order (q'.key (byteView u.mem)) (q'.counter (byteView u.mem)) q'.count i at disclosed
    change choices (q.key (byteView s.mem)) (q.counter (byteView s.mem)) q.count =
      choices (q'.key (byteView u.mem)) (q'.counter (byteView u.mem)) q'.count
    rw [← count] at disclosed ⊢
    exact choices_of_order _ _ _ _ _ (Nat.le_trans (Nat.le_add_left _ _) e.valid.fit) disclosed
  · intro t v left right
    exact ((consequence e left).2.1).trans
      (ret.trans ((consequence g right).2.1).symm)

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    refine ⟨RandomBlock.conformance,?_⟩
    intro b d r f s e
    obtain ⟨t,run,ok,res,_⟩ := verified e
    exact ⟨t,run,ok,res⟩
  have abi : ABIClaim := by
    intro b d r f s e
    obtain ⟨t,run,_,_,h⟩ := verified e
    exact ⟨t,run,h⟩
  have frame : Footprint := by
    intro b d r f s e
    obtain ⟨t,run,_,res,_⟩ := verified e
    exact ⟨t,run,res.frame⟩
  have mem : MemoryClaim := by
    refine ⟨RandomBelow.X86_64.equal,frame,fun _ _ _ _ _ e => covered e,?_⟩
    intro b d r f s u e h
    exact h.call e
  have term : TerminationClaim := by
    intro b d r f s e
    obtain ⟨t,run,_⟩ := verified e
    exact ⟨t,run,fun _ other => Run.unique other run⟩
  exact ⟨ref,abi,mem,term,⟨frame,mem⟩,publicTrace,⟨ref,frame,publicTrace⟩,
    ⟨fun _ => rfl,Crypto.X86_64.NativeRequirements.timing,publicTrace⟩,⟨frame,abi,mem⟩⟩

end Libp2p.Shuffle.X86_64
