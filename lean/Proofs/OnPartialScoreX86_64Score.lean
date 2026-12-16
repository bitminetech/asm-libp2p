import Proofs.OnPartialScoreX86_64Callees
namespace Libp2p.OnPartialScore.X86_64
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



theorem deliverScore (e : Boundary r b s q) (good : connected q) (f : found q) (ac : accept q)
    (h : Held s u)
    (atSite : AtCall s u (b-13408) (b+146) (ptr s) (frame s+24) (accepted b s q)) :
    ∃ t, Piece r b s q u t .deliver ∧ Resume s t (b+146) ∧
      Stable (Rest s q) (saved s) t.mem ∧ Same s t.mem (result s q) ∧ t.mxcsr = nextFlags s q := by
  have v := (validScores e.valid good f).1
  have ent := e.acceptEntry good f ac v u atSite
  obtain ⟨t,run,abi,_,mem,fp,_⟩ := ScoreDelivery.X86_64.verified ent
  refine ⟨t,⟨good,f,ac,atSite.state,atSite.input,atSite.sp,ent,run⟩,deliveryResume h atSite abi,?_⟩
  have ctr := atSite.controls
  have st := wrote (preparedSafe b s q) (p:=link s) (v:=b+146) (fun _ h => .inl h)
  change t.mem = ScoreDelivery.reference .x86_64 write (ptr u) (delivery q) u.mem at mem
  have same := (Same.ofScratch (scratchWrites st)).score q
  have gate : connected q ∧ found q := ⟨good,f⟩
  unfold reference at same
  rw [if_pos gate,if_pos ac,if_pos gate,if_pos ac] at same
  rw [atSite.state,atSite.mem] at mem
  rw [mem,result,reference,if_pos gate,if_pos ac]
  refine ⟨positive (restStack st q) v,same,?_⟩
  unfold ScoreDelivery.X86_64.FlagsResult at fp
  rw [nextFlags,if_pos gate,if_pos ac,← ctr]
  exact fp

theorem invalidScore (e : Boundary r b s q) (good : connected q) (f : found q) (ac : ¬accept q)
    (h : Held s u)
    (atSite : AtCall s u (b+2016) (b+153) (ptr s) (frame s+24) (rejected b s q)) :
    ∃ t, Piece r b s q u t .invalid ∧ Resume s t (b+153) ∧
      Stable (Rest s q) (saved s) t.mem ∧ Same s t.mem (result s q) ∧ t.mxcsr = nextFlags s q := by
  have v := (validScores e.valid good f).2
  have ent := e.rejectEntry good f ac v u atSite
  obtain ⟨t,run,abi,_,mem,fp,_⟩ := ScoreInvalid.X86_64.verified ent
  refine ⟨t,⟨good,f,ac,atSite.state,atSite.input,atSite.sp,ent,run⟩,invalidResume h atSite abi,?_⟩
  have ctr := atSite.controls
  have st := wrote (preparedSafe b s q) (p:=link s) (v:=b+153) (fun _ h => .inl h)
  change t.mem = ScoreInvalid.reference .x86_64 write (ptr u) (reject q) u.mem at mem
  have same := (Same.ofScratch (scratchWrites st)).score q
  have gate : connected q ∧ found q := ⟨good,f⟩
  unfold reference at same
  rw [if_pos gate,if_neg ac,if_pos gate,if_neg ac] at same
  rw [atSite.state,atSite.mem] at mem
  rw [mem,result,reference,if_pos gate,if_neg ac]
  refine ⟨negative (restStack st q) v,same,?_⟩
  unfold ScoreInvalid.X86_64.FlagsResult at fp
  rw [nextFlags,if_pos gate,if_neg ac,← ctr]
  exact fp

end Libp2p.OnPartialScore.X86_64
