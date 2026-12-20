import Proofs.YamuxFrameX86_64Public
import Requirements.YamuxFrameX86_64Equal

namespace Libp2p.YamuxFrame.X86_64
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

theorem routeBound (c : Call) : localCost (route c) ≤ 320 := by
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
  have hfailurePath : localCost (failurePath c) ≤ 10 := by
    unfold failurePath
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,failCallEvents,failureArgsEvents] <;> omega
  have hfinishPath : localCost (finishPath c) ≤ 110 := by
    unfold finishPath
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,afterFinishEvents,finishArgsEvents,finishFrameCallEvents] <;> omega
  have hdataPath : localCost (dataPath c) ≤ 130 := by
    unfold dataPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,afterDataEvents,enoughEvents,getWindowEvents,hasDataEvents,overflowEvents,setLengthEvents] <;> omega
  have hresolvePath : localCost (resolvePath c) ≤ 155 := by
    unfold resolvePath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,addCreditEvents,getSlotEvents,indexArgsEvents,setIndexEvents,slotIndexCallEvents,windowEvents] <;> omega
  have habsentPath : localCost (absentPath c) ≤ 14 := by
    unfold absentPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,afterAbsentEvents,dropIndexEvents,dropLengthEvents,getTypeEvents,noLengthEvents] <;> omega
  have hselectedPath : localCost (selectedPath c) ≤ 170 := by
    unfold selectedPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,absentEvents,setFlagsEvents] <;> omega
  have hsearchPath : localCost (searchPath c) ≤ 190 := by
    unfold searchPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,chooseArgsEvents,chooseCallEvents,getMatchEvents,rejectedEvents] <;> omega
  have hcheckPath : localCost (checkPath c) ≤ 205 := by
    unfold checkPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,badTypeEvents,fetchIDEvents,zeroIDEvents] <;> omega
  have henqueueEvents : (enqueueEvents c).length ≤ 30 := by
    unfold enqueueEvents
    dsimp only
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,afterPingEvents,bumpCountEvents,firstQueuedEvents,oddFirstEvents,oddLastEvents,ping0Events,ping1Events,ping2Events,ping3Events,secondQueuedEvents,thirdQueuedEvents,upperEvents] <;> omega
  have hpingPath : localCost (pingPath c) ≤ 50 := by
    unfold pingPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,fullEvents,getCountEvents,noSynEvents,testSynEvents] <;> omega
  have hheaderPath : localCost (headerPath c) ≤ 275 := by
    unfold headerPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,isPingEvents,sizeBytesEvents,streamIDEvents,typeFlagsEvents] <;> omega
  have hbodyPath : localCost (bodyPath c) ≤ 310 := by
    unfold bodyPath
    repeat' split
    all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,badVersionEvents,leadEvents,versionByteEvents] <;> omega
  unfold route
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,localCost,costAppend,restoreEvents] <;> omega

theorem Piece.limits {k : Stage} {a : Nested} (run : Piece rights c s t a k) :
    Within rights c (s,t,a) k := by
  cases k with
  | code => exact run.1
  | choose => exact run.2.bound
  | closeFrame => exact run.2.bound
  | resolve =>
    change (StreamIndex.X86_64.callTrace c.slotIndex s).length ≤ 13
    change 9 ≤ 13
    decide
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

end Libp2p.YamuxFrame.X86_64
