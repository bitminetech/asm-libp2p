import Requirements.SortScoreX86_64Equal
import Proofs.SortScoreX86_64Follow
namespace Libp2p.SortScore.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem execute {xs : List Tag} (e : Boundary r b s q) (sch : Schedule q xs) :
    ∃ t, Run r b s t q ∧ Segment r b s (events b s q xs) t ∧ Preserved s t ∧
      t.regs.rax = 0 ∧ Output s t q ∧ Footprint s t q := by
  obtain ⟨v,head,h⟩ := startRun e
  have z : Data s q q.input s.mem := ⟨fun _ _ => rfl,e.contents,rfl⟩
  obtain ⟨t,rest,status,abi,d⟩ := follow e sch.1 h z
  have run : Segment r b s (events b s q xs) t := head.append rest
  have foot : Footprint s t q := d.safe
  exact ⟨t,⟨xs,sch,run,abi.2.1⟩,run,abi,status,⟨sorted q,d.contents,foot⟩,foot⟩

theorem unique (e : Boundary r b s q) (x : Run r b s t q) (y : Run r b s u q) : t = u := by
  obtain ⟨_,_,run,ret⟩ := x
  obtain ⟨_,_,run',ret'⟩ := y
  exact segment_unique run run' e.externalReturn ret ret'

theorem publicTrace : PublicTraceClaim := by
  intro r b s t q e f ms src tables stack
  obtain ⟨xs,sch⟩ := schedule q e.valid
  obtain ⟨x,left,one,_⟩ := execute e sch
  obtain ⟨y,right,two,_⟩ := execute f sch
  refine ⟨x,y,xs,left,right,sch,one,two,?_⟩
  have ph (j x p) : phase b s j x p = phase b t j x p := by
    simp only [phase,src,ms,tables,stack]
  have eq : slice b s q = slice b t q := by
    funext k
    cases k <;> simp only [slice,ph]
  rw [events,events,ph,ph,eq]

theorem cost (s : Cpu) (b : Word) {ts : List Tag} (sch : Schedule q ts) :
    (events b s q ts).length ≤ 8 + 32 * (q.input.length * (q.input.length + 3)) := by
  have small (tag : Tag) : (slice b s q tag).length ≤ 32 := by
    cases tag <;> simp only [slice,phase,List.length_append,List.length_map,newKey,oldKey]
    all_goals (try split) <;> (try split) <;> decide
  have bound (xs : List Tag) : (xs.flatMap (slice b s q)).length ≤ 32*xs.length := by
    induction xs with
    | nil => simp
    | cons tag xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      have := small tag
      omega
  have len := sch.2
  have hit := bound ts
  simp only [events,List.length_append,phase,List.length_map,startPath,donePath,
    List.length_nil,List.length_cons]
  omega

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule q e.valid
    obtain ⟨_,run,_,_,_,_,foot⟩ := execute e sch
    exact ⟨_,run,foot⟩
  have effects : EffectsClaim := by
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule q e.valid
    obtain ⟨_,run,_,abi,_,m,_⟩ := execute e sch
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro r b s q e
    obtain ⟨xs,sch⟩ := schedule q e.valid
    obtain ⟨t,run,seg,abi,zero,m,_⟩ := execute e sch
  · exact ⟨t,run,zero,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,fun _ other => unique e other run,xs,sch,seg,cost s b sch⟩
  · exact ⟨t,run,zero,m⟩

end Libp2p.SortScore.X86_64
