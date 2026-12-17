import Requirements.MsTakeARM64Equal
import Proofs.MsTakeARM64Execution
namespace Libp2p.MsTake.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}


theorem unique (e : CallBoundary b s q) (x : Run b s t q) (y : Run b s u q) : t = u := by
  obtain ⟨_,_,run,ret⟩ := x
  obtain ⟨_,_,run',ret'⟩ := y
  exact segment_unique run run' e.returnOutside ret ret'

theorem publicTrace : PublicTraceClaim := by
  intro b s t q e f ms src io
  obtain ⟨xs,sch⟩ := (schedule e.valid).1
  obtain ⟨x,left,one,_⟩ := execute e sch
  obtain ⟨y,right,two,_⟩ := execute f sch
  refine ⟨x,y,xs,left,right,sch,one,two,?_⟩
  have same (j k : Nat) : event b s q j k = event b t q j k := by
    funext i
    simp only [event,ms,src,io]
  have blocks : blockTrace b s q = blockTrace b t q := by
    funext l
    rw [blockTrace,blockTrace,same]
  rw [events,events,blocks,same]

theorem cost {xs : List Label} (s : State) (b : Word) (sch : Schedule q xs) :
    (events b s q xs).length ≤ 26 + 180*q.incoming.length := by
  have bound (ys : List Label) : (ys.flatMap (blockTrace b s q)).length ≤ 15*ys.length := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have small : (blockTrace b s q l).length ≤ 15 := by
        rw [blockTrace,List.length_map]
        cases l.block <;> decide
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have := bound xs
  have := sch.2
  simp only [events,List.length_append,List.length_map,startPath,endPath,List.length_cons,List.length_nil]
  omega

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨xs,sch⟩ := (schedule e.valid).1
    obtain ⟨_,run,_,_,_,_,foot⟩ := execute e sch
    exact ⟨_,run,foot⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨xs,sch⟩ := (schedule e.valid).1
    obtain ⟨_,run,_,abi,_,m,_⟩ := execute e sch
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨⟨xs,sch⟩,valid⟩ := schedule e.valid
    obtain ⟨t,run,seg,abi,zero,m,_⟩ := execute e sch
  · exact ⟨t,run,zero,valid,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,fun _ other => unique e other run,xs,sch,seg,cost s b sch⟩
  · exact ⟨t,run,zero,m⟩

end Libp2p.MsTake.ARM64
