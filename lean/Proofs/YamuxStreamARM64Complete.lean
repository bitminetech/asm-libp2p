import Proofs.YamuxStreamARM64Return
import Proofs.YamuxStreamARM64Reset
namespace Libp2p.YamuxStream.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open StreamReset.ARM64 (widen thenWrite Kept)

def Complete (b : Word) (s : State) (q : Request) (t : State) (xs : List Block) :=
  ∃ v, Chain b s q t v xs ∧ Preserved s v ∧ ptr v = 0 ∧ Footprint s v q ∧ Same s v.mem (reference Memory.write64 Memory.write32 (ptr s) (out s) q s.mem)

theorem extendCode {xs : List Block} {path : List (Fin 64)}
    (part : Part b s q path t u) (next : Complete b s q u xs) :
    Complete b s q t (.code path :: xs) := by
  obtain ⟨v,run,h⟩ := next
  exact ⟨v,⟨u,part,run⟩,h⟩

theorem extendCall {xs : List Block} {k : Block} (part : Piece b s q t u k)
    (next : Complete b s q u xs) : Complete b s q t (k :: xs) := by
  obtain ⟨v,run,h⟩ := next
  exact ⟨v,⟨u,part,run⟩,h⟩

theorem done (e : CallBoundary b s q) (d : Live s t (b+244))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (ok : Same s m (reference Memory.write64 Memory.write32 (ptr s) (out s) q s.mem)) : Complete b s q t finish := by
  subst m
  have g := allChanges st
  obtain ⟨v,part,abi,z,last⟩ := restore e d.pc d.running d.sp d.env d.regs g (keep0 e st) (keep8 e st)
  refine ⟨v,⟨v,part,rfl⟩,abi,z,?_,?_⟩
  · unfold Footprint
    rw [last]
    exact ⟨g.1,g.2.2.2⟩
  · rw [last]; exact ok

theorem outputRest (st : Stable (Rest s q) (saved s) m) (v : Word) :
    Stable (Rest s q) (saved s) (Memory.write64 m (out s) v) :=
  st.word (fun _ g => .inr (.inr (.inr g)))

theorem protocol (e : CallBoundary b s q) (d : Live s t (b+236))
    (mem : t.mem = found s q) (o : out t = out s)
    (dec : decideFrame q = .protocolError) : Complete b s q t rejected := by
  obtain ⟨v,part,live,memory⟩ := stepReject e d mem (foundRest s q) o
  refine extendCode part (done e live memory (outputRest (foundRest s q) _) ?_)
  rw [reference,dec]
  exact (foundBefore s q).publish _

theorem resetDone (e : CallBoundary b s q) (d : Live s t (b+216))
    (mem : t.mem = m) (syn : q.side = 0) (miss : lookup q q.side = 0) (valid : peerID q = true)
    (dec : decideFrame q = .reset) (input : ResetInput b s q m)
    (st : Stable (Rest s q) (saved s) m)
    (co : Memory.read64 m (frame s+64) = ptr s+conn q)
    (ok : Same s m (Memory.write64 s.mem (out s) 0)) : Complete b s q t queued := by
  obtain ⟨u,part,h,k⟩ := resetCall e d mem st co
  obtain ⟨v,run,lv,g,eq⟩ := runReset e syn miss valid input st h k ok
  obtain ⟨w,jmp,lw,last⟩ := stepResumereset e lv rfl g
  refine extendCode part (extendCall run (extendCode jmp (done e lw last g ?_)))
  rw [reference,dec]
  exact eq

theorem outbound (e : CallBoundary b s q) (d : Live s t (b+76))
    (mem : t.mem = found s q) (o : out t = out s)
    (val : t.readReg64 .x3 = lookup q q.side) (ord : q.side ≠ 0) :
    Complete b s q t (ordinary q) := by
  obtain ⟨x,part,lx,mx,ox⟩ := stepCheck e d mem o val
  unfold ordinary
  apply extendCode part
  by_cases miss : lookup q q.side = 0
  · rw [if_pos miss] at lx ⊢
    obtain ⟨u,p,h,k,z⟩ := otherCall e lx mx ox
    obtain ⟨v,run,lv,mv⟩ := runFind h k z (e.otherEntry ord miss u k z)
    have st := outputRest (againRest s q) (lookup q 0)
    obtain ⟨w,jmp,lw,mw⟩ := stepResumeother e lv mv st
    refine extendCode p (extendCall run (extendCode jmp (done e lw mw st ?_)))
    rw [reference,secondTry e.valid ord miss]
    exact (againBefore s q).publish _
  · rw [if_neg miss] at lx ⊢
    refine done e lx mx (foundRest s q) ?_
    rw [reference,firstHit e.valid ord miss]
    exact (initialBefore s q).publish _

end Libp2p.YamuxStream.ARM64
