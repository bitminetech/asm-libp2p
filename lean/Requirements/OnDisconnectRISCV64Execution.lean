import Models.OnDisconnectRISCV64Search
import Models.OnDisconnectRISCV64Other
import Models.OnDisconnectRISCV64Nested
import Models.OnDisconnectRISCV64Events
import Requirements.OnDisconnectRISCV64Closing
import Models.OnDisconnectHistory
import Models.OnDisconnectRISCV64Sites
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (closeState c p) c.a.q (initial c.a (view p s))

def Ready (c : Call) (p : Mapping) (s : Machine) (before : States c.a) (r : Round) :=
  OtherEnvironment c p s before r ∧ CloseEnvironment c p s before r

def Plan (c : Call) (p : Mapping) (s : Machine) : List Round → States c.a → Prop
  | [], before => Ready c p s before c.a.q.last
  | r :: rs, before => Ready c p s before r ∧
      Plan c p s rs (closeState c p r.request before)

def Environment (c : Call) (p : Mapping) (s : Machine) :=
  SearchEnvironment c p s ∧
  (lookup c.a.q ≠ 0 → Plan c p s c.a.q.secondary (initial c.a (view p s)))

abbrev Record := Machine × ConnClose.RISCV64.Report
abbrev Report := Machine × List Record

def beginEvents (c : Call) := leadEvents c ++ preparePeerEvents c ++ searchCallEvents c
def checkEvents (c : Call) := readPeerEvents c ++ absentEvents c
def setupEvents (c : Call) :=
  getPeerEvents c ++ getPrimaryEvents c ++ savePrimaryEvents c ++ setKeyEvents c
def probeEvents (c : Call) := findArgsEvents c ++ otherCallEvents c
def selectEvents (c : Call) (last : Bool) :=
  readOtherEvents c ++ chooseEvents c ++ (if last then useFirstEvents c else []) ++
    closeArgsEvents c ++ closeCallEvents c
def retryEvents (c : Call) := readAgainEvents c ++ repeatCloseEvents c

def Iteration (c : Call) (p : Mapping) (r : Round) (last : Bool) (s : Machine) (x : Record) (u : Machine) :=
  ∃ a b d, Segment c.base c.caller s (probeEvents c) x.1 ∧ OtherRun c p r x.1 a ∧
    Segment c.base c.caller a (selectEvents c last) b ∧ CloseRun c p r b x.2 d ∧
    Segment c.base c.caller d (retryEvents c) u

def Loop (c : Call) (p : Mapping)  : List Round → Machine → List Record → Machine → Prop
  | [], s, [x], u => Iteration c p c.a.q.last true s x u
  | r :: rs, s, x :: xs, u => ∃ t, Iteration c p r false s x t ∧ Loop c p rs t xs u
  | _, _, _, _ => False

def Body (c : Call) (p : Mapping) (s : Machine) (xs : List Record) (u : Machine) :=
  if lookup c.a.q = 0 then xs = [] ∧ u = s
  else ∃ t, Segment c.base c.caller s (setupEvents c) t ∧ Loop c p c.a.q.secondary t xs u

def Execution (c : Call) (p : Mapping) (s : Machine) (tr : Report) (u : Machine) :=
  ∃ a b d, Segment c.base c.caller s (beginEvents c) tr.1 ∧ SearchRun c p tr.1 a ∧
    Segment c.base c.caller a (checkEvents c) b ∧ Body c p b tr.2 d ∧ Segment c.base c.caller d (restoreEvents c) u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some 0#64 ∧
  (result c p s).2 (project c.a (view p u))

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u


end Libp2p.OnDisconnect.RISCV64
