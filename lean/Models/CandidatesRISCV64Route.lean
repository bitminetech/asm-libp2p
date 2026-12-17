import Models.CandidatesRISCV64Trace
noncomputable section
namespace Libp2p.Candidates.RISCV64

def scoreTest (q : Request) (i : Nat) := decide (sufficient (q.rows i).score q.floor)
def scoreRoute (q : Request) (i : Nat) : List (Fin 80) :=
  scorePath ++ (newKey (q.rows i).score ++ (thresholdPath ++ (oldKey q.floor ++ cmpPath)))

def timeTest (q : Request) (i : Nat) : Bool :=
  if ¬q.now < (q.rows i).backoff then scoreTest q i else false
def timeRoute (q : Request) (i : Nat) : List (Fin 80) :=
  timePath ++ (if ¬q.now < (q.rows i).backoff then scoreRoute q i else [])

def backoffTest (q : Request) (i : Nat) : Bool :=
  if q.refuse &&& 256 = 0 then scoreTest q i else timeTest q i
def backoffRoute (q : Request) (i : Nat) : List (Fin 80) :=
  backoffPath ++ (if q.refuse &&& 256 = 0 then scoreRoute q i else timeRoute q i)

def refuseTest (q : Request) (i : Nat) : Bool :=
  if (q.rows i).membership &&& (q.refuse &&& 255) = 0 then backoffTest q i else false
def refuseRoute (q : Request) (i : Nat) : List (Fin 80) :=
  refusePath ++ (if (q.rows i).membership &&& (q.refuse &&& 255) = 0 then backoffRoute q i else [])

def memberTest (q : Request) (i : Nat) : Bool :=
  if (q.rows i).membership &&& ((q.need ||| 1) &&& 255) = ((q.need ||| 1) &&& 255) then refuseTest q i else false
def memberRoute (q : Request) (i : Nat) : List (Fin 80) :=
  memberPath ++ (if (q.rows i).membership &&& ((q.need ||| 1) &&& 255) = ((q.need ||| 1) &&& 255) then refuseRoute q i else [])

def requireTest (q : Request) (i : Nat) : Bool :=
  if (q.rows i).flags &&& 1 ≠ 0 then memberTest q i else false
def requireRoute (q : Request) (i : Nat) : List (Fin 80) :=
  requirePath ++ (if (q.rows i).flags &&& 1 ≠ 0 then memberRoute q i else [])

def outboundTest (q : Request) (i : Nat) : Bool :=
  if q.need &&& 512 = 0 then memberTest q i else requireTest q i
def outboundRoute (q : Request) (i : Nat) : List (Fin 80) :=
  outboundPath ++ (if q.need &&& 512 = 0 then memberRoute q i else requireRoute q i)

def streamTest (q : Request) (i : Nat) : Bool :=
  if (q.rows i).stream ≠ -1 then outboundTest q i else false
def streamRoute (q : Request) (i : Nat) : List (Fin 80) :=
  streamPath ++ (if (q.rows i).stream ≠ -1 then outboundRoute q i else [])

def flagTest (q : Request) (i : Nat) : Bool :=
  if (q.rows i).flags &&& 2 ≠ 0 then streamTest q i else false
def flagRoute (q : Request) (i : Nat) : List (Fin 80) :=
  flagPath ++ (if (q.rows i).flags &&& 2 ≠ 0 then streamRoute q i else [])

def statusTest (q : Request) (i : Nat) : Bool :=
  if (q.rows i).state = 1 then flagTest q i else false
def statusRoute (q : Request) (i : Nat) : List (Fin 80) :=
  statusPath ++ (if (q.rows i).state = 1 then flagRoute q i else [])

def visit (c : Call) (i : Nat) :=
  let j := (selected c.q i).length
  phase c i j checkPath ++ (phase c i j (statusRoute c.q i) ++
    (if accepts c.q (c.q.rows i) then
      phase c i j emitPath ++ phase c i (j+1) nextPath
    else phase c i j nextPath))

def rounds (c : Call) : Nat → List Observation
  | 0 => phase c 0 0 startPath
  | i+1 => rounds c i ++ visit c i

def events (c : Call) :=
  rounds c c.q.count ++
    (phase c c.q.count (reference c.q).length checkPath ++ phase c c.q.count (reference c.q).length finishPath)

end Libp2p.Candidates.RISCV64
