import Proofs.ScoreDuplicateX86_64Callees
namespace Libp2p.ScoreDuplicate.X86_64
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



theorem deliverScore (e : Boundary r b s q) (ac : accept q)
    (h : Held s u)
    (atSite : AtCall s u (b-240) (b+127) (ptr s) (frame s+24) (accepted b s q)) :
    ∃ t, Piece r b s q u t .deliver ∧ Resume s t (b+127) ∧
      Stable (Rest s q) (saved s) t.mem ∧ Same s t.mem (result s q) ∧ t.mxcsr = nextFlags s q := by
  have v := e.valid.deliver
  have ent := e.acceptEntry ac v u atSite
  obtain ⟨t,run,abi,_,mem,fp,_⟩ := ScoreDelivery.X86_64.verified ent
  refine ⟨t,⟨ac,atSite.state,atSite.input,atSite.sp,ent,run⟩,deliveryResume h atSite abi,?_⟩
  have ctr := atSite.controls
  have st := wrote (preparedSafe s q 0) (p:=link s) (v:=b+127) (fun _ h => .inl h)
  change t.mem = ScoreDelivery.reference .x86_64 write (ptr u) (delivery q) u.mem at mem
  have same := (Same.ofScratch (scratchWrites st)).score q
  have nr : ¬record q := by
    intro h
    have e0 := h.1
    have e1 : q.status = 1 := ac.1
    rw [e0] at e1
    contradiction
  have gate : accept q ∨ penalize q := .inl ac
  unfold reference at same
  rw [if_neg nr,if_pos ac,if_neg nr,if_pos ac] at same
  rw [atSite.state,atSite.mem] at mem
  rw [mem,result,reference,if_neg nr,if_pos ac]
  refine ⟨positive (restStack st q) v,same,?_⟩
  unfold ScoreDelivery.X86_64.FlagsResult at fp
  rw [nextFlags,if_pos gate,if_pos ac,← ctr]
  exact fp

theorem invalidScore (e : Boundary r b s q) (ac : penalize q)
    (h : Held s u)
    (atSite : AtCall s u (b+15184) (b+158) (ptr s) (frame s+24) (rejected b s q)) :
    ∃ t, Piece r b s q u t .invalid ∧ Resume s t (b+158) ∧
      Stable (Rest s q) (saved s) t.mem ∧ Same s t.mem (result s q) ∧ t.mxcsr = nextFlags s q := by
  have v := e.valid.invalid
  have ent := e.rejectEntry ac v u atSite
  obtain ⟨t,run,abi,_,mem,fp,_⟩ := ScoreInvalid.X86_64.verified ent
  refine ⟨t,⟨ac,atSite.state,atSite.input,atSite.sp,ent,run⟩,invalidResume h atSite abi,?_⟩
  have ctr := atSite.controls
  have st := wrote (preparedSafe s q 1) (p:=link s) (v:=b+158) (fun _ h => .inl h)
  change t.mem = ScoreInvalid.reference .x86_64 write (ptr u) (reject q) u.mem at mem
  have same := (Same.ofScratch (scratchWrites st)).score q
  have nr : ¬record q := by
    intro h
    have e0 := h.1
    have e1 : q.status = 2 := ac
    rw [e0] at e1
    contradiction
  have gate : accept q ∨ penalize q := .inr ac
  have na : ¬accept q := by
    intro h
    have a := h.1
    rw [show q.status = 2 from ac] at a
    contradiction
  unfold reference at same
  rw [if_neg nr,if_neg na,if_pos ac,if_neg nr,if_neg na,if_pos ac] at same
  rw [atSite.state,atSite.mem] at mem
  rw [mem,result,reference,if_neg nr,if_neg na,if_pos ac]
  refine ⟨negative (restStack st q) v,same,?_⟩
  unfold ScoreInvalid.X86_64.FlagsResult at fp
  rw [nextFlags,if_pos gate,if_neg na,← ctr]
  exact fp

end Libp2p.ScoreDuplicate.X86_64
