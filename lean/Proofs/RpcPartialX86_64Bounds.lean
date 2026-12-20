import Proofs.RpcPartialX86_64Cost

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

variable {es : List Observation}


theorem stageBound (c : Call) (x y : Word) (n : Nat) :
    (stageBytesEvents c x y n).length ≤ 10*n := by
  induction n generalizing x y with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [stageBytesEvents]
    have limit := ih (x+1) (y+1)
    simp only [List.length_append,List.length_cons,List.length_nil,
      stageOneEvents,stageIncEvents,stageMoreEvents]
    omega

theorem publishBound (c : Call) (x y : Word) (n : Nat) :
    (publishBytesEvents c x y n).length ≤ 10*n := by
  induction n generalizing x y with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [publishBytesEvents]
    have limit := ih (x+1) (y+1)
    simp only [List.length_append,List.length_cons,List.length_nil,
      publishOneEvents,publishIncEvents,publishMoreEvents]
    omega

theorem gateBound (c : Call) : (gateEvents c).length ≤ 80 := by
  simp only [gateEvents]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,
    leadEvents,getConfigEvents,disabledEvents,peerAddressEvents,peerMaskEvents,unsupportedEvents,rememberPeerEvents,emptyFieldsEvents] <;> omega

theorem checkBound (c : Call) (f : Fields) : (checkEvents c f).length ≤ 20 := by
  simp only [checkEvents]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,
    getGroupEvents,absentGroupEvents,getSizeEvents,emptyTopicEvents,longTopicEvents] <;> omega

theorem deliveryBound (c : Call) (f : Fields) : (deliveryEvents c f).length ≤ 70 := by
  simp only [deliveryEvents,filterEvents]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,
    flagEvents,getIndexEvents,missingEvents,discardEvents,subscriptionEvents,saveFlagsEvents,topicRowEvents,topicMaskEvents,wantedEvents,remainingEvents,nothingLeftEvents] <;> omega

theorem growing (q : Request) (f : Fields) : (topic q f).length ≤ q.bytes.length := by
  simp only [topic,List.length_take,List.length_drop];omega

theorem packBound (c : Call) (f : Fields) :
    (packEvents c f).length ≤ 30 + 10*c.a.q.bytes.length := by
  have copy := stageBound c (c.a.state + word (c.a.q.offset+f.topic.start)) (c.frame+208) (topic c.a.q f).length
  have fit := growing c.a.q f
  simp only [packEvents,List.length_append,List.length_cons,List.length_nil,startTopicEvents,
    hashArgsEvents,digestCallEvents]
  omega

theorem emitBound (c : Call) (f : Fields) :
    (emitEvents c f).length ≤ 90 + 10*c.a.q.bytes.length := by
  have copy := publishBound c (c.frame+208) (c.a.dest+88) (topic c.a.q f).length
  have fit := growing c.a.q f
  simp only [emitEvents,copyNameEvents,storeEvents,fixedEvents,putMetaEvents,putMessageEvents]
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,firstWordsEvents,
    groupWordsEvents,emptyMetadataEvents,metadataOffsetEvents,messageSizeEvents,emptyMessageEvents,
    messageOffsetEvents,startNameEvents,oneEvents,acceptedEvents,saveOutcomeEvents] <;> omega

theorem routeBound (c : Call) : localCost (route c) ≤ 512 + 20*c.a.q.bytes.length := by
  have ignore : localCost (ignorePath c) ≤ 40 := by exact of_decide_eq_true rfl
  have action (f : Fields) : localCost (reservePath c f) ≤ 160 + 10*c.a.q.bytes.length := by
    have h := emitBound c f
    rw [reservePath,costAppend]
    split <;> simp only [localCost,reservationEvents,actionArgsEvents,reserveCallEvents,overflowEvents,
      restoreEvents,shortEvents,List.length_append,List.length_cons,List.length_nil] <;> omega
  have search (f : Fields) : localCost (searchPath c f) ≤ 300 + 20*c.a.q.bytes.length := by
    have h := packBound c f
    have j := deliveryBound c f
    have a := action f
    rw [searchPath,costAppend]
    split <;> simp only [localCost,locateEvents,findArgsEvents,findCallEvents,
      List.length_append,List.length_cons,List.length_nil] <;> omega
  have check : localCost (checkPath c) ≤ 350 + 20*c.a.q.bytes.length := by
    unfold checkPath
    split
    · omega
    · rename_i f _
      have q := search f
      have h := checkBound c f
      rw [localCost]
      split <;> omega
  have gate := gateBound c
  rw [route,localCost]
  split
  · omega
  · simp only [localCost];omega

theorem bounded {tr : Report} (run : Execution rights c s es tr u) : Bounded c es tr :=
  ⟨routeBound c,run.1.limits⟩

end Libp2p.RpcPartial.X86_64
