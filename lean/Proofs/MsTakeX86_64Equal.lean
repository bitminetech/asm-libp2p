import Requirements.MsTakeX86_64Equal
import Proofs.MsTakeX86_64Execution
namespace Libp2p.MsTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem unique (e : Boundary r b s q) (x : Run r b s t q) (y : Run r b s u q) : t = u := by
  obtain ⟨_,_,run,ret⟩ := x
  obtain ⟨_,_,run',ret'⟩ := y
  exact segment_unique run run' e.externalReturn ret ret'

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q e f ms src io stack
  obtain ⟨xs,sch⟩ := (schedule e.valid).1
  obtain ⟨x,left,one,_⟩ := execute e sch
  obtain ⟨y,right,two,_⟩ := execute f sch
  refine ⟨x,y,xs,left,right,sch,one,two,?_⟩
  have same (j k : Nat) : event b s q j k = event b t q j k := by
    funext i
    simp only [event,ms,src,io,stack]
  have blocks : blockTrace b s q = blockTrace b t q := by
    funext l
    rw [blockTrace,blockTrace,same]
  rw [events,events,blocks,same]

theorem cost {xs : List Label} (s : Cpu) (b : Word) (sch : Schedule q xs) :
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
    intro r b s q e
    obtain ⟨xs,sch⟩ := (schedule e.valid).1
    obtain ⟨_,run,_,_,_,_,foot⟩ := execute e sch
    exact ⟨_,run,foot⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨xs,sch⟩ := (schedule e.valid).1
    obtain ⟨_,run,_,abi,_,m,_⟩ := execute e sch
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨⟨xs,sch⟩,valid⟩ := schedule e.valid
    obtain ⟨t,run,seg,abi,zero,m,_⟩ := execute e sch
  · exact ⟨t,run,zero,valid,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,fun _ other => unique e other run,xs,sch,seg,cost s b sch⟩
  · exact ⟨t,run,zero,m⟩

end Libp2p.MsTake.X86_64
