import Requirements.FieldBytesARM64Equal
import Proofs.FieldBytesARM64Execution
namespace Libp2p.FieldBytes.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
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
  intro b s t q e f ms src
  obtain ⟨xs,sch⟩ := (schedule e.valid).2
  obtain ⟨x,left,one,_⟩ := execute e sch
  obtain ⟨y,right,two,_⟩ := execute f sch
  refine ⟨x,y,xs,left,right,sch,one,two,?_⟩
  have same (j : Nat) : event b s q j = event b t q j := by
    funext i
    simp only [event,ms,src]
  have blocks : blockTrace b s q = blockTrace b t q := by
    funext l
    rw [blockTrace,blockTrace,same]
  have rounds : roundTrace b s q = roundTrace b t q := by
    funext l
    rw [roundTrace,roundTrace,blocks,same]
  rw [events,events,rounds,same]

theorem cost {xs : List Round} (s : State) (b : Word) (sch : Schedule q xs) :
    (events b s q xs).length ≤ 16 + 580 * (q.input.length + 1) := by
  have bound (ys : List Label) : (ys.flatMap (blockTrace b s q)).length ≤ 24*ys.length := by
    induction ys with
    | nil => simp
    | cons l ys ih =>
      have small : (blockTrace b s q l).length ≤ 24 := by
        rw [blockTrace,List.length_map]
        cases l.block <;> decide
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have small (ls : List Label) (d : Decision) (h : ls.length ≤ 23) :
      (roundTrace b s q ⟨ls,d⟩).length ≤ 580 := by
    have hd : (decidePath d).length ≤ 18 := by cases d <;> decide
    have := bound ls
    simp only [roundTrace,List.length_append,List.length_map]
    omega
  have total {n f ys v} (p : Search q n f ys v) :
      (ys.flatMap (roundTrace b s q)).length ≤ 580 * ys.length := by
    induction p with
    | @done _ _ ls _ _ d _ _ h _ =>
      simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,
        List.length_nil,Nat.zero_add,Nat.mul_one] using small ls d h
    | @more _ _ ls _ _ d _ _ _ h _ _ _ ih =>
      have := small ls d h
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have hx := total sch.1
  have := sch.2
  simp only [events,List.length_append,List.length_map,startPath,endPath,List.length_cons,List.length_nil]
  omega

theorem equal : Discv5.Baseline.Equal requirements := by
  have mem : MemoryClaim := by
    intro b s q e
    obtain ⟨xs,sch⟩ := (schedule e.valid).2
    obtain ⟨_,run,_,_,_,_,foot⟩ := execute e sch
    exact ⟨_,run,foot⟩
  have effects : EffectsClaim := by
    intro b s q e
    obtain ⟨xs,sch⟩ := (schedule e.valid).2
    obtain ⟨_,run,_,abi,_,m,_⟩ := execute e sch
    exact ⟨_,run,abi,m⟩
  refine ⟨?_,?_,mem,?_,⟨mem,effects⟩,publicTrace,?_,⟨by decide +kernel,publicTrace⟩,effects⟩
  all_goals
    intro b s q e
    obtain ⟨valid,⟨xs,sch⟩⟩ := schedule e.valid
    obtain ⟨t,run,seg,abi,zero,m,_⟩ := execute e sch
  · exact ⟨t,run,zero,valid,m⟩
  · exact ⟨t,run,abi⟩
  · exact ⟨t,run,fun _ other => unique e other run,xs,sch,seg,cost s b sch⟩
  · exact ⟨t,run,zero,m⟩

end Libp2p.FieldBytes.ARM64
