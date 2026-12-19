import Models.OnDisconnectARM64Search
import Models.OnDisconnectARM64Other
import Models.OnDisconnectARM64Nested
import Models.OnDisconnectARM64Events
import Requirements.OnDisconnectARM64Closing
import Models.OnDisconnectHistory
import Models.OnDisconnectARM64Sites

namespace Libp2p.OnDisconnect.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def result (c : Call) (s : State) :=
  reference (closeState c) c.a.q (initial c.a s.mem)

def Ready (c : Call) (s : State) (before : States c.a) (r : Round) :=
  OtherEnvironment c s before r ∧ CloseEnvironment c s before r

def Plan (c : Call) (s : State) : List Round → States c.a → Prop
  | [], before => Ready c s before c.a.q.last
  | r :: rs, before => Ready c s before r ∧
      Plan c s rs (closeState c r.request before)

def Environment (c : Call) (s : State) :=
  SearchEnvironment c s ∧
  (lookup c.a.q ≠ 0 → Plan c s c.a.q.secondary (initial c.a s.mem))

abbrev Record := State × ConnClose.ARM64.Report
abbrev Report := State × List Record

def beginEvents (c : Call) := leadEvents c ++ preparePeerEvents c ++ searchCallEvents c
def checkEvents (c : Call) := readPeerEvents c ++ absentEvents c
def setupEvents (c : Call) :=
  getPeerEvents c ++ getPrimaryEvents c ++ savePrimaryEvents c ++ setKeyEvents c
def probeEvents (c : Call) := findArgsEvents c ++ otherCallEvents c
def selectEvents (c : Call) (last : Bool) :=
  readOtherEvents c ++ chooseEvents c ++ (if last then useFirstEvents c else []) ++
    closeArgsEvents c ++ closeCallEvents c
def retryEvents (c : Call) := readAgainEvents c ++ repeatCloseEvents c

def Iteration (c : Call) (r : Round) (last : Bool) (s : State) (x : Record) (u : State) :=
  ∃ a b d, Segment c.base s (probeEvents c) x.1 ∧ OtherRun c r x.1 a ∧
    Segment c.base a (selectEvents c last) b ∧ CloseRun c r b x.2 d ∧
    Segment c.base d (retryEvents c) u

def Loop (c : Call)  : List Round → State → List Record → State → Prop
  | [], s, [x], u => Iteration c c.a.q.last true s x u
  | r :: rs, s, x :: xs, u => ∃ t, Iteration c r false s x t ∧ Loop c rs t xs u
  | _, _, _, _ => False

def Body (c : Call) (s : State) (xs : List Record) (u : State) :=
  if lookup c.a.q = 0 then xs = [] ∧ u = s
  else ∃ t, Segment c.base s (setupEvents c) t ∧ Loop c c.a.q.secondary t xs u

def Execution (c : Call) (s : State) (tr : Report) (u : State) :=
  ∃ a b d, Segment c.base s (beginEvents c) tr.1 ∧ SearchRun c tr.1 a ∧
    Segment c.base a (checkEvents c) b ∧ Body c b tr.2 d ∧ Segment c.base d (restoreEvents c) u

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = 0 ∧
  (result c s).2 (project c.a u.mem)

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.OnDisconnect.ARM64
