import Proofs.YamuxStreamX86_64Return
import Proofs.YamuxStreamX86_64Reset
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


def Complete (r : Rights) (b : Word) (s : Cpu) (q : Request) (t : Cpu) (xs : List Block) :=
  ∃ v, Chain r b s q t v xs ∧ Preserved s v ∧ v.regs.rax = 0 ∧ Footprint s v q ∧ Same s v.mem (reference write (fun m p x => m.writeSize .d p (x.setWidth 64)) (ptr s) (out s) q s.mem)

theorem extendCode {xs : List Block} {path : List (Fin 65)}
    (part : Part r b s q path t u) (next : Complete r b s q u xs) :
    Complete r b s q t (.code path :: xs) := by
  obtain ⟨v,run,h⟩ := next
  exact ⟨v,⟨u,part,run⟩,h⟩

theorem extendCall {xs : List Block} {k : Block} (part : Piece r b s q t u k)
    (next : Complete r b s q u xs) : Complete r b s q t (k :: xs) := by
  obtain ⟨v,run,h⟩ := next
  exact ⟨v,⟨u,part,run⟩,h⟩

theorem done (e : Boundary r b s q) (d : Live s t (b+284))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (ok : Same s m (reference write (fun m p x => m.writeSize .d p (x.setWidth 64)) (ptr s) (out s) q s.mem)) : Complete r b s q t finish := by
  subst m
  have g := allChanges st
  obtain ⟨v,part,abi,z,last⟩ := restore e d g
  refine ⟨v,⟨v,part,rfl⟩,abi,z,?_,?_⟩
  · unfold Footprint
    rw [last]
    exact g
  · rw [last]; exact ok

theorem outputRest (st : Stable (Rest s q) (saved s) m) (v : Word) :
    Stable (Rest s q) (saved s) (write m (out s) v) :=
  wrote st (fun _ g => .inr (.inr (.inr (.inr g))))

theorem protocol (e : Boundary r b s q) (d : Live s t (b+277))
    (mem : t.mem = found b s q) (o : out t = out s)
    (dec : decideFrame q = .protocolError) : Complete r b s q t rejected := by
  obtain ⟨v,part,live,memory⟩ := stepReject e d mem (foundRest b s q) o
  refine extendCode part (done e live memory (outputRest (foundRest b s q) _) ?_)
  rw [reference,dec]
  exact (foundBefore b s q).publish _

theorem resetDone (e : Boundary r b s q) (d : Live s t (b+253))
    (mem : t.mem = m) (syn : q.side = 0) (miss : lookup q q.side = 0) (valid : peerID q = true)
    (dec : decideFrame q = .reset) (input : ResetInput b s q m)
    (st : Stable (Rest s q) (saved s) m)
    (co : read m (frame s+48) = ptr s+conn q)
    (ok : Same s m (write s.mem (out s) 0)) : Complete r b s q t queued := by
  obtain ⟨u,part,h,k⟩ := resetCall e d mem st co
  obtain ⟨v,run,lv,g,eq⟩ := runReset e syn miss valid input st h k ok
  obtain ⟨w,jmp,lw,last⟩ := stepResumereset e lv rfl g
  refine extendCode part (extendCall run (extendCode jmp (done e lw last g ?_)))
  rw [reference,dec]
  exact eq

theorem outbound (e : Boundary r b s q) (d : Live s t (b+87))
    (mem : t.mem = found b s q) (o : out t = out s)
    (val : t.regs.rax = lookup q q.side) (ord : q.side ≠ 0) :
    Complete r b s q t (ordinary q) := by
  obtain ⟨x,part,lx,mx,ox⟩ := stepCheck e d mem o val
  unfold ordinary
  apply extendCode part
  by_cases miss : lookup q q.side = 0
  · rw [if_pos miss] at lx ⊢
    obtain ⟨u,p,h,k,z⟩ := otherCall e lx mx ox
    obtain ⟨v,run,lv,mv⟩ := runFind h k z (e.otherEntry ord miss u k z)
    have st := outputRest (againRest b s q) (lookup q 0)
    obtain ⟨w,jmp,lw,mw⟩ := stepResumeother e lv mv st
    refine extendCode p (extendCall run (extendCode jmp (done e lw mw st ?_)))
    rw [reference,secondTry e.valid ord miss]
    exact (againBefore b s q).publish _
  · rw [if_neg miss] at lx ⊢
    refine done e lx mx (foundRest b s q) ?_
    rw [reference,firstHit e.valid ord miss]
    exact (initialBefore b s q).publish _

end Libp2p.YamuxStream.X86_64
