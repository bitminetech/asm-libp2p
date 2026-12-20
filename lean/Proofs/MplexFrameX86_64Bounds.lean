import Proofs.MplexFrameX86_64Public
import Requirements.MplexFrameX86_64Equal

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

theorem localTiming : instructions.all timingSafe = true := by
  decide +kernel


theorem costAppend (a b : List Stage) : localCost (a ++ b) = localCost a + localCost b := by
  induction a with
  | nil => simp [localCost]
  | cons k _ ih => cases k <;> simp only [List.cons_append,localCost,ih,Nat.add_assoc]

theorem routeBound (c : Call) : localCost (route c) ≤ 224 := by
  have hvalidateEvents : (validateEvents c).length ≤ 24 := by
    unfold validateEvents
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,badIDEvents,getFlagEvents,getIDEvents,getLengthEvents,leadEvents,reservedEvents,tooLongEvents] <;> omega
  have hsetupEvents : (setupEvents c).length ≤ 17 := by
    unfold setupEvents
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,findArgsEvents,findCallEvents,initFrameEvents] <;> omega
  have hputPrevEvents : (putPrevEvents c).length ≤ 12 := by
    unfold putPrevEvents
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,linkPrevEvents,loadPrevEvents,noPrevEvents] <;> omega
  have hputNextEvents : (putNextEvents c).length ≤ 12 := by
    unfold putNextEvents
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,linkNextEvents,loadNextEvents,noNextEvents] <;> omega
  have hputPeerEvents : (putPeerEvents c).length ≤ 25 := by
    unfold putPeerEvents
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,copyPeerEvents,getKindEvents,getPeerEvents,locatePeerEvents,noPeerEvents,otherKindEvents] <;> omega
  have hformEvents : (formEvents c).length ≤ 100 := by
    unfold formEvents
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,copyConnEvents,copyStreamEvents,selectStreamEvents,setHandleEvents,setReleaseEvents,skipReleaseEvents] <;> omega
  have hsignalEvents : (signalEvents c).length ≤ 12 := by
    unfold signalEvents
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,afterFinEvents,deferSignalEvents,finValueEvents,isResetEvents,rstValueEvents,setSignalEvents,signalLengthEvents] <;> omega
  have hpayloadEvents : (payloadEvents c).length ≤ 9 := by
    unfold payloadEvents
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,afterDataEvents,dataLengthEvents,dropIndexEvents,hasDataEvents] <;> omega
  have hfailurePath : localCost (failurePath c) ≤ 10 := by
    unfold failurePath
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,failCallEvents,failureArgsEvents] <;> omega
  have hresetPath : localCost (resetPath c) ≤ 18 := by
    unfold resetPath
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,afterResetEvents,resetArgsEvents,resetCallEvents,resetWordsEvents] <;> omega
  have hcreatePath : localCost (createPath c) ≤ 34 := by
    unfold createPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,createArgsEvents,createCallEvents,createdEvents,getSlotEvents] <;> omega
  have hnewPath : localCost (newPath c) ≤ 40 := by
    unfold newPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,duplicateEvents] <;> omega
  have hfinishPath : localCost (finishPath c) ≤ 110 := by
    unfold finishPath
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,afterFinishEvents,finishArgsEvents,finishFrameCallEvents] <;> omega
  have hsignalPath : localCost (signalPath c) ≤ 125 := by
    unfold signalPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend] <;> omega
  have hresolvePath : localCost (resolvePath c) ≤ 150 := by
    unfold resolvePath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,dataFlagEvents,indexArgsEvents,setIndexEvents,signaledEvents,slotIndexCallEvents] <;> omega
  have hexistingPath : localCost (existingPath c) ≤ 155 := by
    unfold existingPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,missingEvents] <;> omega
  have hsearchPath : localCost (searchPath c) ≤ 188 := by
    unfold searchPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,existingEvents,getMatchEvents] <;> omega
  unfold route
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,restoreEvents] <;> omega

theorem Piece.limits {k : Stage} {a : Nested} (run : Piece rights c s t a k) :
    Within rights c (s,t,a) k := by
  cases k with
  | code => exact run.1
  | find => exact run.2.bound
  | create => exact run.2.bound
  | closeFrame => exact run.2.bound
  | resolve =>
    change (StreamIndex.X86_64.callTrace c.slotIndex s).length ≤ 13
    change 9 ≤ 13
    decide
  | reset =>
    simp only [Within,MuxRst.X86_64.callTrace,List.length_map,MuxRst.X86_64.path]
    split <;> decide
  | fail =>
    obtain ⟨tr,eq,sub⟩ := run
    exact ⟨tr,eq,sub.bound⟩

theorem Path.limits {ks : List Stage} {tr : Report} (run : Path rights c s ks tr u) :
    Limits rights c ks tr := by
  induction run with
  | done => exact True.intro
  | next p _ ih => exact ⟨p.limits,ih⟩

theorem bounded {tr : Report} (run : Execution rights c s tr u) : Bounded rights c tr :=
  ⟨routeBound c,Path.limits run⟩

end Libp2p.MplexFrame.X86_64
