import Proofs.RpcMsgX86_64Cost

namespace Libp2p.RpcMsg.X86_64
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

theorem copyDataBound (c : Call) (x y : Word) (n : Nat) :
    (copyDataBytesEvents c x y n).length ≤ 10*n := by
  induction n generalizing x y with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [copyDataBytesEvents]
    have limit := ih (x+1) (y+1)
    simp only [List.length_append,List.length_cons,List.length_nil,
      copyDataOneEvents,copyDataIncEvents,copyDataMoreEvents]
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

theorem vacancyBound (c : Call) (i : Nat) (xs : List Word) :
    (vacancyEvents c i xs).length ≤ 4 + 11*xs.length := by
  induction xs generalizing i with
  | nil => exact of_decide_eq_true rfl
  | cons e es ih =>
    have h := ih (i+1)
    rw [vacancyEvents]
    split <;> simp only [List.length_append,List.length_cons,List.length_nil,
      fullEvents,checkRowEvents,vacantEvents,advanceRowEvents,nextSlotEvents] <;> omega

theorem payloadBound (c : Call) (f : Fields) :
    (payloadEvents c f).length ≤ 20 + 10*c.a.q.bytes.length := by
  have bound := copyDataBound c (bodySource c.a f) (bodyDest c.a f) (payload c.a.q f).length
  have fit : (payload c.a.q f).length ≤ c.a.q.bytes.length := by
    simp only [payload,List.length_take,List.length_drop];omega
  unfold bodySource bodyDest outputOffset at bound
  unfold payloadEvents
  split <;> simp only [dataDestEvents,zeroBytesEvents,dataStartEvents,List.length_cons,List.length_append,List.length_nil] <;> omega

theorem deliveryBound (c : Call) (f : Fields) :
    (deliveryEvents c f).length ≤ 50 + 10*c.a.q.bytes.length := by
  have h := publishBound c (c.frame+208) (c.a.dest+56) (topic c.a.q f).length
  have lim := growing c.a.q f
  simp only [deliveryEvents,updateCountEvents,startActionEvents,giveHandlesEvents,giveBodyEvents,
    paddingEvents,nameStartEvents,List.length_append,List.length_cons,List.length_nil]
  omega

theorem routeBound (c : Call) :
    localCost (route c) ≤ 1024 + 30*c.a.q.bytes.length + 11*c.a.q.heads.length := by
  have ignore : localCost (ignorePath c) ≤ 40 := by exact of_decide_eq_true rfl
  have send (f : Fields) (j : Nat) : localCost (sendPath c f j) ≤ 210 + 20*c.a.q.bytes.length := by
    have bound := payloadBound c f
    have lim := deliveryBound c f
    simp only [sendPath,localCost]
    split <;> simp only [localCost,readOffEvents,exhaustedEvents,pendingEvents,setHeaderEvents,
      setOwnerEvents,setBodyEvents,setTimeEvents,eraseFirstEvents,eraseLastEvents,
      List.length_append,List.length_cons,List.length_nil] <;> omega
  have reserve (f : Fields) (j : Nat) : localCost (reservePath c f j) ≤ 300 + 20*c.a.q.bytes.length := by
    have lim := send f j
    simp only [reservePath,localCost,roomEvents]
    split <;> simp only [localCost,saveSlotEvents,readSpaceEvents,requiredEvents,enoughEvents,
      allocArgsEvents,allocCallEvents,overflowEvents,shortEvents,List.length_append,List.length_cons,List.length_nil] <;> omega
  have valid (f : Fields) :
      localCost (validPath c f) ≤ 360 + 20*c.a.q.bytes.length + 11*c.a.q.heads.length := by
    have lim := vacancyBound c 0 c.a.q.heads
    simp only [validPath,localCost,choiceEvents,freeArgsEvents,List.length_append,List.length_cons,List.length_nil]
    split
    · omega
    · rename_i j _ _
      have h := reserve f j
      omega
  have active (f : Fields) :
      localCost (selectedPath c f) ≤ 480 + 20*c.a.q.bytes.length + 11*c.a.q.heads.length := by
    have lim := valid f
    simp only [selectedPath,localCost,inspectSigningEvents]
    repeat' split
    all_goals simp only [localCost,rejectEvents,scoreArgsEvents,invalidCallEvents,rejectedEvents,
      readFlagEvents,signedFieldEvents,readLimitEvents,smallDataEvents,
      List.length_append,List.length_cons,List.length_nil] <;> omega
  have search (f : Fields) :
      localCost (searchPath c f) ≤ 800 + 30*c.a.q.bytes.length + 11*c.a.q.heads.length := by
    have h := packBound c f
    have j := active f
    simp only [searchPath,localCost,locateEvents,findArgsEvents,findCallEvents,decisionEvents]
    repeat' split
    all_goals simp only [localCost,getIndexEvents,missingEvents,locateRowEvents,inspectRowEvents,
      inactiveEvents,List.length_append,List.length_cons,List.length_nil] <;> omega
  have check : localCost (checkPath c) ≤ 875 + 30*c.a.q.bytes.length + 11*c.a.q.heads.length := by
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

end Libp2p.RpcMsg.X86_64
