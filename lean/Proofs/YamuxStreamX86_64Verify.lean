import Proofs.YamuxStreamX86_64Complete
namespace Libp2p.YamuxStream.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem allocate (e : Boundary r b s q) (d : Live s t (b+170))
    (mem : t.mem = found b s q) (o : out t = out s)
    (count : t.regs.rax = q.backlog)
    (syn : q.side = 0) (miss : lookup q q.side = 0) (valid : peerID q = true)
    (space : q.backlog.toNat < 256) : Complete r b s q t (opened q) := by
  obtain ⟨u,part,h,k,z⟩ := makeCall e d mem o count
  have entry : MakeEntry b s q u := ⟨k,z⟩
  have call := e.makeEntry syn miss valid space u entry
  obtain ⟨v,run,lv,mv,st,savedStack⟩ := makeRun e entry h call
  have value := createdReads entry call
  have same := createdSame entry
  rw [←mv] at value same
  have co := (savedStack 48 (by decide)).trans (connCreating e)
  have inc := (savedStack 56 (by decide)).trans (incCreating e)
  obtain ⟨w,test,lw,mw,slot⟩ := stepNew e lv rfl st value
  have dec := eligible syn miss ((parity q).mp valid)
  unfold opened
  apply extendCode part
  apply extendCall run
  apply extendCode test
  by_cases empty : StreamNew.slot q.stream = 0
  · rw [if_pos empty] at lw ⊢
    rw [if_pos (.inr empty)] at dec
    rw [zeroRef e.valid empty] at same
    exact resetDone e lw mw syn miss valid dec (.inr ⟨space,empty,u,entry,mv⟩) st co same
  · rw [if_neg empty] at lw ⊢
    rw [if_neg (not_or.mpr ⟨Nat.not_le.mpr space,empty⟩)] at dec
    obtain ⟨y,ack,ly,my⟩ := stepAck e lw mw st empty slot co inc
    refine extendCode ack (done e ly my (countStage e (ackStage e st empty)) ?_)
    rw [reference,dec]
    exact (same.put _ _).put _ _

theorem accept (e : Boundary r b s q) (d : Live s t (b+155))
    (mem : t.mem = found b s q) (o : out t = out s)
    (co : t.regs.rcx = ptr s+conn q)
    (syn : q.side = 0) (miss : lookup q q.side = 0) (valid : peerID q = true) :
    Complete r b s q t (admitted q) := by
  obtain ⟨u,part,lu,mu,ou,count⟩ := stepBacklog e d mem o co
  unfold admitted
  apply extendCode part
  by_cases full : 256 ≤ q.backlog.toNat
  · rw [if_pos full] at lu ⊢
    have dec := eligible syn miss ((parity q).mp valid)
    rw [if_pos (.inl full)] at dec
    refine resetDone e lu mu syn miss valid dec (.inl ⟨full,rfl⟩) (foundRest b s q) (connFound e) ?_
    rw [found,miss]
    exact (initialBefore b s q).publish _
  · rw [if_neg full] at lu ⊢
    exact allocate e lu mu ou count syn miss valid (Nat.lt_of_not_ge full)

theorem inbound (e : Boundary r b s q) (d : Live s t (b+124))
    (mem : t.mem = found b s q) (o : out t = out s)
    (val : t.regs.rax = lookup q q.side) (syn : q.side = 0) :
    Complete r b s q t (incoming q) := by
  obtain ⟨x,part,lx,mx,ox⟩ := stepDuplicate e d mem o val
  unfold incoming
  apply extendCode part
  by_cases miss : lookup q q.side = 0
  · rw [if_pos miss] at lx ⊢
    obtain ⟨y,p,ly,my,oy,co⟩ := stepParity e lx mx ox
    unfold uniqueSyn
    apply extendCode p
    by_cases bad : (q.flags ^^^ q.stream.wire) &&& 1#64 = 0
    · rw [if_pos bad] at ly
      rw [if_neg (fun h => (parity q).mp h bad)]
      exact protocol e ly my oy (wrong syn bad)
    · rw [if_neg bad] at ly
      have valid := (parity q).mpr bad
      rw [if_pos valid]
      exact accept e ly my oy co syn miss valid
  · rw [if_neg miss] at lx ⊢
    exact protocol e lx mx ox (duplicate syn miss)

theorem verified (e : Boundary r b s q) :
    ∃ v, Run r b s v q ∧ Preserved s v ∧ v.regs.rax = 0 ∧ Footprint s v q ∧ Same s v.mem (reference write (fun m p x => m.writeSize .d p (x.setWidth 64)) (ptr s) (out s) q s.mem) := by
  obtain ⟨u,v,start,run,lv,mv⟩ := firstFind e
  obtain ⟨w,branch,lw,mw,o,val⟩ := stepBranch e lv mv
  change Complete r b s q s (route q)
  unfold route
  apply extendCode start
  apply extendCall run
  apply extendCode branch
  by_cases syn : q.side = 0
  · rw [if_pos syn] at lw ⊢
    exact inbound e lw mw o val syn
  · rw [if_neg syn] at lw ⊢
    exact outbound e lw mw o val syn

end Libp2p.YamuxStream.X86_64
