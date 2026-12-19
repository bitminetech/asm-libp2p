import Proofs.ShuffleRISCV64Unique
import Proofs.ShuffleDisclosure
import Proofs.ShuffleRISCV64Covered

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r f : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000


set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000


variable {v : CPU} {c : Machine}

theorem consequence (e : Entry b d r f s m) (run : Run b d r f s m t a) :
    RandomBelow.RISCV64.ABI s t m a := by
  obtain ⟨v,c,other,_,_,abi⟩ := verified e
  obtain ⟨rfl,rfl⟩ := run.unique other
  exact abi

theorem publicTrace : PublicTraceClaim := by
  refine ⟨RandomBelow.RISCV64.publicTrace, fun _ _ _ _ _ _ h => ⟨h.layout,h.link⟩,?_⟩
  intro b d r f s m u l e g same ret disclosed
  let q := buffers b d r f s
  let q' := buffers b d r f u
  obtain ⟨stack,args,data,first,count,_⟩ := same
  change q.count = q'.count at count
  have plans (p k : Nat) : q.plan p k = q'.plan p k := by
    unfold q q' Layout.plan Layout.addr Layout.start
    rw [stack,args,data,first]
  refine ⟨?_,fun p k j => by rw [plans p k],?_⟩
  · unfold Disclosed at disclosed
    change ∀ i, i < q.count → order (q.key s.mem) (q.counter s.mem) q.count i =
      order (q'.key u.mem) (q'.counter u.mem) q'.count i at disclosed
    change choices (q.key s.mem) (q.counter s.mem) q.count =
      choices (q'.key u.mem) (q'.counter u.mem) q'.count
    rw [← count] at disclosed ⊢
    exact choices_of_order _ _ _ _ _ (Nat.le_trans (Nat.le_add_left _ _) e.valid.fit) disclosed
  · intro t a v c left right
    exact ((consequence e left).2.2.1).trans
      (ret.trans ((consequence g right).2.2.1).symm)

theorem equal : Discv5.Baseline.Equal requirements := by
  have ref : ReferenceClaim := by
    refine ⟨RandomBlock.conformance,?_⟩
    intro b d r f s m e
    obtain ⟨t,a,run,ok,res,_⟩ := verified e
    exact ⟨t,a,run,ok,res⟩
  have abi : ABIClaim := by
    intro b d r f s m e
    obtain ⟨t,a,run,_,_,h⟩ := verified e
    exact ⟨t,a,run,h⟩
  have frame : Footprint := by
    intro b d r f s m e
    obtain ⟨t,a,run,_,res,_⟩ := verified e
    exact ⟨t,a,run,res.frame⟩
  have mem : MemoryClaim := by
    refine ⟨RandomBelow.RISCV64.equal,frame,fun _ _ _ _ _ _ e => covered e,?_⟩
    intro b d r f s m u l e h
    exact h.call e
  have term : TerminationClaim := by
    intro b d r f s m e
    obtain ⟨t,a,run,_⟩ := verified e
    exact ⟨t,a,run,fun _ _ other => Run.unique other run⟩
  exact ⟨ref,abi,mem,term,⟨frame,mem⟩,publicTrace,⟨ref,frame,publicTrace⟩,
    ⟨by intro d j; interval_cases j <;> rfl,modeled_baseline.instructionTiming,publicTrace⟩,⟨frame,abi,mem⟩⟩

end Libp2p.Shuffle.RISCV64
