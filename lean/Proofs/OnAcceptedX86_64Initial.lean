import Proofs.HeapAllocX86_64Start
import Proofs.OnAcceptedX86_64Allocate
namespace Libp2p.OnAccepted.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)




def quiet (s : Cpu) (q : Request) (a : Word) :=
  scratch s a ∨ Region (ptr s) q.allocation.heap.extent a

theorem extend (h : Stable (Core s q) (ins s) m) : Stable (Rest s q) (ins s) m := by
  apply weaken h
  rintro a (h|h|h|h)
  · exact .inl h
  · exact .inr (.inl h)

  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

theorem quietWrite (h : Stable (Core s q) (ins s) m) : Stable (quiet s q) s.mem m := by
  apply chain (weaken (insAll s) (fun _ a => .inl (.inl a)))
  apply weaken h
  rintro a (x|x|x|x)
  · exact .inl (.inr (.inl x))
  · exact .inl (.inl (sub 24 (by decide) x))
  · exact .inl (.inr (.inr x))
  · exact .inr x

theorem joinKept (l : Kept s t) (r : Kept t u) : Kept s u := by
  unfold Kept at *
  grind

theorem actionRead (e : Boundary r b s q) (h : Stable (Core s q) (ins s) m)
    (i : Nat) (hi : i+8 ≤ q.size) : read m (out s+word i) = read s.mem (out s+word i) := by
  exact (quietWrite h).read (fun _ a d => e.actionApart _ d (sub i hi a))

theorem eventRead (e : Boundary r b s q) (h : Stable (Rest s q) (ins s) m)
    (i : Nat) (hi : i+8 ≤ 56) : read m (arg s+word i) = read s.mem (arg s+word i) := by
  exact (allChanges h).read (fun _ a d => (e.separate _ d).2.1 (sub i hi a))

theorem allocate (e : Boundary r b s q) :
    ∃ x t, Part r b s q startPath s x ∧ Piece r b s q x t .allocate ∧
      Live s t (b+50) ∧ t.mem = allocated b s q ∧
      Stable (Core s q) (ins s) (allocated b s q) ∧
      View read (ptr s) (frame s+48) q.allocation (allocated b s q) (word (OnAccepted.start q)) := by
  obtain ⟨x,init,args,d⟩ := ready e
  have ent := e.allocateEntry x args
  obtain ⟨t,run,abi,_,mem,_⟩ := ConnNew.X86_64.verified ent
  refine ⟨x,t,init,⟨args,ent,run⟩,?_,mem.trans (linked args),coreChanges ent args,observed e args⟩

  refine ⟨abi.2.1.trans args.1.ret,abi.2.2.2,?_,joinKept d abi.1⟩
  rw [abi.2.2.1,args.1.sp,link,BitVec.sub_add_cancel]

end Libp2p.OnAccepted.X86_64
