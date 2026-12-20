import Proofs.RpcSubX86_64Cost

namespace Libp2p.RpcSub.X86_64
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

theorem growing (q : Request) (f : Fields) : (topic q f).length ≤ q.bytes.length := by
  simp only [topic,List.length_take,List.length_drop];omega

theorem packBound (c : Call) (f : Fields) :
    (packEvents c f).length ≤ 30 + 10*c.a.q.bytes.length := by
  have copy := stageBound c (c.a.state + word (c.a.q.offset+f.topic.start)) (c.frame+208) (topic c.a.q f).length
  have fit := growing c.a.q f
  simp only [packEvents,List.length_append,List.length_cons,List.length_nil,startTopicEvents,
    hashArgsEvents,digestCallEvents]
  omega

theorem vacancyBound (c : Call) (i : Nat) (xs : List TopicFind.Entry) :
    (vacancyEvents c i xs).length ≤ 4 + 10*xs.length := by
  induction xs generalizing i with
  | nil => exact of_decide_eq_true rfl
  | cons e es ih =>
    have h := ih (i+1)
    rw [vacancyEvents]
    split <;> simp only [List.length_append,List.length_cons,List.length_nil,
      fullEvents,checkRowEvents,vacantEvents,advanceRowEvents,nextSlotEvents] <;> omega

theorem choiceBound (c : Call) (f : Fields) :
    (choiceEvents c f).length ≤ 30 + 10*c.a.q.entries.length := by
  have h := vacancyBound c 0 c.a.q.entries
  unfold choiceEvents
  repeat' split
  all_goals simp only [List.length_append,List.length_cons,List.length_nil,
    getIndexEvents,foundEvents,getSubscriptionEvents,missingEvents,freeArgsEvents] <;> omega

theorem clearBound (c : Call) (p : Word) (n : Nat) :
    (clearEvents c p n).length ≤ 6*n := by
  induction n generalizing p with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := ih (p+8)
    rw [clearEvents]
    simp only [List.length_append,List.length_cons,List.length_nil,clearWordEvents,clearMoreEvents]
    omega

theorem joinBound (c : Call) (f : Fields) (ix : Nat) :
    (joinEvents c f ix).length ≤ 400 + 10*c.a.q.bytes.length := by
  have h := clearBound c (c.a.topic ix+32) 53
  have u := publishBound c (c.frame+208) (c.a.topic ix+32) (topic c.a.q f).length
  have v := growing c.a.q f
  unfold joinEvents
  split <;> simp only [List.length_append,List.length_cons,List.length_nil,readIndexEvents,
    existingEvents,installEvents,initRowEvents,startClearEvents,startPublishEvents,
    addOneEvents,refreshEventsAt,setFlagsEvents,updatedEvents] <;> omega

theorem routeBound (c : Call) :
    localCost (route c) ≤ 1024 + 20*c.a.q.bytes.length + 10*c.a.q.entries.length := by
  have ignore : localCost (ignorePath c) ≤ 40 := by exact of_decide_eq_true rfl
  have tidy (i : Nat) : localCost (tidyPath c i) ≤ 95 := by
    rw [tidyPath,localCost,tidyEvents]
    split <;> simp only [List.length_append,List.length_cons,List.length_nil,dropFanoutEvents,
      dropSubscriberEvents,checkUnusedEvents,keepRowEvents,releaseEvents] <;> omega
  have depart (i : Nat) : localCost (departPath c i) ≤ 145 := by
    have h := tidy i
    rw [departPath,localCost]
    split <;> simp only [localCost,meshEvents,meshBitEvents,offMeshEvents,removeEvents,
      removeArgsEvents,removeCallEvents,List.length_append,List.length_cons,List.length_nil] <;> omega
  have note (f : Fields) (i : Nat) : localCost (notifyPath c f i) ≤ 550 + 10*c.a.q.bytes.length := by
    have h := depart i
    have j := joinBound c f i
    unfold notifyPath
    repeat' split
    all_goals simp only [localCost,prepareNote,notifyArgsEvents,notifyCallEvents,overflowEvents,
      classifyEvents,readBitEvents,departureEvents,shortEvents,List.length_append,List.length_cons,
      List.length_nil] <;> omega
  have compare (f : Fields) (i : Nat) : localCost (comparePath c f i) ≤ 640 + 10*c.a.q.bytes.length := by
    have h := note f i
    rw [comparePath,localCost,compareEvents]
    repeat' split
    all_goals simp only [localCost,flagEvents,subscriptionEvents,topicRowEvents,subscribedEvents,
      transitionEvents,inactiveEvents,refreshEvents,refreshEventsAt,setFlagsEvents,updatedEvents,
      List.length_append,List.length_cons,List.length_nil] <;> omega
  have search (f : Fields) :
      localCost (searchPath c f) ≤ 800 + 20*c.a.q.bytes.length + 10*c.a.q.entries.length := by
    have h := packBound c f
    have j := choiceBound c f
    simp only [searchPath,localCost,locateEvents,findArgsEvents,findCallEvents,
      List.length_append,List.length_cons,List.length_nil]
    split
    · omega
    · rename_i i _
      have a := compare f i
      omega
  have check : localCost (checkPath c) ≤ 875 + 20*c.a.q.bytes.length + 10*c.a.q.entries.length := by
    unfold checkPath
    split
    · omega
    · rename_i f _
      have q := search f
      rw [localCost,checkEvents]
      repeat' split
      all_goals simp only [getSizeEvents,emptyTopicEvents,longTopicEvents,
        List.length_append,List.length_cons,List.length_nil] <;> omega
  simp only [route,localCost,gateEvents,leadEvents,peerAddressEvents,rememberPeerEvents,
    emptyFieldsEvents,List.length_append,List.length_cons,List.length_nil]
  omega

theorem bounded {tr : Report} (run : Execution rights c s es tr u) : Bounded c es tr :=
  ⟨routeBound c,Path.limits run⟩

end Libp2p.RpcSub.X86_64
