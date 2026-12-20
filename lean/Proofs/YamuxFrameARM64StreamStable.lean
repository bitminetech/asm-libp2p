import Proofs.YamuxStreamARM64Equal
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

def frameComplete (b : Word) (s : State) (q : Request) (t : State) (xs : List Block) :=
  ∃ v, Chain b s q t v xs ∧ Preserved s v ∧ ptr v = 0 ∧ Stable (owned s q) s.mem v.mem ∧ Same s v.mem (reference Memory.write64 Memory.write32 (ptr s) (out s) q s.mem)

theorem frameExtendCode {xs : List Block} {path : List (Fin 64)}
    (part : Part b s q path t u) (next : frameComplete b s q u xs) :
    frameComplete b s q t (.code path :: xs) := by
  obtain ⟨v,run,h⟩ := next
  exact ⟨v,⟨u,part,run⟩,h⟩

theorem frameExtendCall {xs : List Block} {k : Block} (part : Piece b s q t u k)
    (next : frameComplete b s q u xs) : frameComplete b s q t (k :: xs) := by
  obtain ⟨v,run,h⟩ := next
  exact ⟨v,⟨u,part,run⟩,h⟩

theorem frameDone (e : CallBoundary b s q) (d : Live s t (b+244))
    (mem : t.mem = m) (st : Stable (Rest s q) (saved s) m)
    (ok : Same s m (reference Memory.write64 Memory.write32 (ptr s) (out s) q s.mem)) : frameComplete b s q t finish := by
  subst m
  have g := allChanges st
  obtain ⟨v,part,abi,z,last⟩ := restore e d.pc d.running d.sp d.env d.regs g (keep0 e st) (keep8 e st)
  refine ⟨v,⟨v,part,rfl⟩,abi,z,?_,?_⟩
  · rw [last]; exact g
  · rw [last]; exact ok

theorem frameOutputRest (st : Stable (Rest s q) (saved s) m) (v : Word) :
    Stable (Rest s q) (saved s) (Memory.write64 m (out s) v) :=
  st.word (fun _ g => .inr (.inr (.inr g)))

theorem frameProtocol (e : CallBoundary b s q) (d : Live s t (b+236))
    (mem : t.mem = found s q) (o : out t = out s)
    (dec : decideFrame q = .protocolError) : frameComplete b s q t rejected := by
  obtain ⟨v,part,live,memory⟩ := stepReject e d mem (foundRest s q) o
  refine frameExtendCode part (frameDone e live memory (frameOutputRest (foundRest s q) _) ?_)
  rw [reference,dec]
  exact (foundBefore s q).publish _

theorem frameResetDone (e : CallBoundary b s q) (d : Live s t (b+216))
    (mem : t.mem = m) (syn : q.side = 0) (miss : lookup q q.side = 0) (valid : peerID q = true)
    (dec : decideFrame q = .reset) (input : ResetInput b s q m)
    (st : Stable (Rest s q) (saved s) m)
    (co : Memory.read64 m (frame s+64) = ptr s+conn q)
    (ok : Same s m (Memory.write64 s.mem (out s) 0)) : frameComplete b s q t queued := by
  obtain ⟨u,part,h,k⟩ := resetCall e d mem st co
  obtain ⟨v,run,lv,g,eq⟩ := runReset e syn miss valid input st h k ok
  obtain ⟨w,jmp,lw,last⟩ := stepResumereset e lv rfl g
  refine frameExtendCode part (frameExtendCall run (frameExtendCode jmp (frameDone e lw last g ?_)))
  rw [reference,dec]
  exact eq

theorem frameOutbound (e : CallBoundary b s q) (d : Live s t (b+76))
    (mem : t.mem = found s q) (o : out t = out s)
    (val : t.readReg64 .x3 = lookup q q.side) (ord : q.side ≠ 0) :
    frameComplete b s q t (ordinary q) := by
  obtain ⟨x,part,lx,mx,ox⟩ := stepCheck e d mem o val
  unfold ordinary
  apply frameExtendCode part
  by_cases miss : lookup q q.side = 0
  · rw [if_pos miss] at lx ⊢
    obtain ⟨u,p,h,k,z⟩ := otherCall e lx mx ox
    obtain ⟨v,run,lv,mv⟩ := runFind h k z (e.otherEntry ord miss u k z)
    have st := frameOutputRest (againRest s q) (lookup q 0)
    obtain ⟨w,jmp,lw,mw⟩ := stepResumeother e lv mv st
    refine frameExtendCode p (frameExtendCall run (frameExtendCode jmp (frameDone e lw mw st ?_)))
    rw [reference,secondTry e.valid ord miss]
    exact (againBefore s q).publish _
  · rw [if_neg miss] at lx ⊢
    refine frameDone e lx mx (foundRest s q) ?_
    rw [reference,firstHit e.valid ord miss]
    exact (initialBefore s q).publish _



theorem frameAllocate (e : CallBoundary b s q) (d : Live s t (b+140))
    (mem : t.mem = found s q) (o : out t = out s)
    (count : t.readReg64 .x4 = q.backlog)
    (syn : q.side = 0) (miss : lookup q q.side = 0) (valid : peerID q = true)
    (space : q.backlog.toNat < 256) : frameComplete b s q t (opened q) := by
  obtain ⟨u,part,h,k,z⟩ := makeCall e d mem o count
  have entry : MakeEntry b s q u := ⟨k,z⟩
  have call := e.makeEntry syn miss valid space u entry
  obtain ⟨v,run,lv,mv,st,savedStack⟩ := makeRun e entry h call
  have value := createdReads entry call
  have same := createdSame entry
  rw [←mv] at value same
  have co := (savedStack 64 (by decide)).trans (connCreating e)
  have inc := (savedStack 72 (by decide)).trans (incCreating e)
  obtain ⟨w,test,lw,mw,slot⟩ := stepNew e lv rfl st value
  have dec := eligible syn miss ((parity q).mp valid)
  unfold opened
  apply frameExtendCode part
  apply frameExtendCall run
  apply frameExtendCode test
  by_cases empty : StreamNew.slot q.stream = 0
  · rw [if_pos empty] at lw ⊢
    rw [if_pos (.inr empty)] at dec
    rw [zeroRef e.valid empty] at same
    exact frameResetDone e lw mw syn miss valid dec (.inr ⟨space,empty,u,entry,mv⟩) st co same
  · rw [if_neg empty] at lw ⊢
    rw [if_neg (not_or.mpr ⟨Nat.not_le.mpr space,empty⟩)] at dec
    obtain ⟨y,ack,ly,my⟩ := stepAck e lw mw st empty slot co inc
    refine frameExtendCode ack (frameDone e ly my (countStage e (ackStage e st empty)) ?_)
    rw [reference,dec]
    exact (same.put _ _).put _ _

theorem frameAccept (e : CallBoundary b s q) (d : Live s t (b+128))
    (mem : t.mem = found s q) (o : out t = out s)
    (co : t.readReg64 .x3 = ptr s+conn q)
    (syn : q.side = 0) (miss : lookup q q.side = 0) (valid : peerID q = true) :
    frameComplete b s q t (admitted q) := by
  obtain ⟨u,part,lu,mu,ou,count⟩ := stepBacklog e d mem o co
  unfold admitted
  apply frameExtendCode part
  by_cases full : 256 ≤ q.backlog.toNat
  · rw [if_pos full] at lu ⊢
    have dec := eligible syn miss ((parity q).mp valid)
    rw [if_pos (.inl full)] at dec
    refine frameResetDone e lu mu syn miss valid dec (.inl ⟨full,rfl⟩) (foundRest s q) (connFound e) ?_
    rw [found,miss]
    exact (initialBefore s q).publish _
  · rw [if_neg full] at lu ⊢
    exact frameAllocate e lu mu ou count syn miss valid (Nat.lt_of_not_ge full)

theorem frameInbound (e : CallBoundary b s q) (d : Live s t (b+100))
    (mem : t.mem = found s q) (o : out t = out s)
    (val : t.readReg64 .x3 = lookup q q.side) (syn : q.side = 0) :
    frameComplete b s q t (incoming q) := by
  obtain ⟨x,part,lx,mx,ox⟩ := stepDuplicate e d mem o val
  unfold incoming
  apply frameExtendCode part
  by_cases miss : lookup q q.side = 0
  · rw [if_pos miss] at lx ⊢
    obtain ⟨y,p,ly,my,oy,co⟩ := stepParity e lx mx ox
    unfold uniqueSyn
    apply frameExtendCode p
    by_cases bad : (q.flags ^^^ q.stream.wire) &&& 1#64 = 0
    · rw [if_pos bad] at ly
      rw [if_neg (fun h => (parity q).mp h bad)]
      exact frameProtocol e ly my oy (wrong syn bad)
    · rw [if_neg bad] at ly
      have valid := (parity q).mpr bad
      rw [if_pos valid]
      exact frameAccept e ly my oy co syn miss valid
  · rw [if_neg miss] at lx ⊢
    exact frameProtocol e lx mx ox (duplicate syn miss)

theorem frameVerified (e : CallBoundary b s q) :
    ∃ v, Run b s v q ∧ Preserved s v ∧ ptr v = 0 ∧ Stable (owned s q) s.mem v.mem ∧ Same s v.mem (reference Memory.write64 Memory.write32 (ptr s) (out s) q s.mem) := by
  obtain ⟨u,v,start,run,lv,mv⟩ := firstFind e
  obtain ⟨w,branch,lw,mw,o,val⟩ := stepBranch e lv mv
  change frameComplete b s q s (route q)
  unfold route
  apply frameExtendCode start
  apply frameExtendCall run
  apply frameExtendCode branch
  by_cases syn : q.side = 0
  · rw [if_pos syn] at lw ⊢
    exact frameInbound e lw mw o val syn
  · rw [if_neg syn] at lw ⊢
    exact frameOutbound e lw mw o val syn

end Libp2p.YamuxStream.ARM64
