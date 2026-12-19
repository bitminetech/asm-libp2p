import Models.OnDisconnectX86_64Search
import Models.OnDisconnectX86_64Other
import Models.OnDisconnectX86_64Nested
import Models.OnDisconnectX86_64Events
import Requirements.OnDisconnectX86_64Closing
import Models.OnDisconnectHistory
import Models.OnDisconnectX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)



def result (c : Call) (s : Cpu) :=
  reference (closeState c) c.a.q (initial c.a (byteView s.mem))

def Ready (rights : Rights) (c : Call) (s : Cpu) (before : States c.a) (r : Round) :=
  OtherEnvironment rights c s before r ∧ CloseEnvironment rights c s before r

def Plan (rights : Rights) (c : Call) (s : Cpu) : List Round → States c.a → Prop
  | [], before => Ready rights c s before c.a.q.last
  | r :: rs, before => Ready rights c s before r ∧
      Plan rights c s rs (closeState c r.request before)

def Environment (rights : Rights) (c : Call) (s : Cpu) :=
  SearchEnvironment c s ∧
  (lookup c.a.q ≠ 0 → Plan rights c s c.a.q.secondary (initial c.a (byteView s.mem)))

abbrev Record := Cpu × ConnClose.X86_64.Report
abbrev Report := Cpu × List Record

def beginEvents (c : Call) := leadEvents c ++ preparePeerEvents c ++ searchCallEvents c
def checkEvents (c : Call) := readPeerEvents c ++ absentEvents c
def setupEvents (c : Call) :=
  getPeerEvents c ++ getPrimaryEvents c ++ savePrimaryEvents c ++ setKeyEvents c
def probeEvents (c : Call) := findArgsEvents c ++ otherCallEvents c
def selectEvents (c : Call) (last : Bool) :=
  readOtherEvents c ++ chooseEvents c ++ (if last then useFirstEvents c else []) ++
    closeArgsEvents c ++ closeCallEvents c
def retryEvents (c : Call) := readAgainEvents c ++ repeatCloseEvents c

def Iteration (rights : Rights) (c : Call) (r : Round) (last : Bool) (s : Cpu) (x : Record) (u : Cpu) :=
  ∃ a b d, Segment rights c.base s (probeEvents c) x.1 ∧ OtherRun rights c r x.1 a ∧
    Segment rights c.base a (selectEvents c last) b ∧ CloseRun rights c r b x.2 d ∧
    Segment rights c.base d (retryEvents c) u

def Loop (rights : Rights) (c : Call)  : List Round → Cpu → List Record → Cpu → Prop
  | [], s, [x], u => Iteration rights c c.a.q.last true s x u
  | r :: rs, s, x :: xs, u => ∃ t, Iteration rights c r false s x t ∧ Loop rights c rs t xs u
  | _, _, _, _ => False

def Body (rights : Rights) (c : Call) (s : Cpu) (xs : List Record) (u : Cpu) :=
  if lookup c.a.q = 0 then xs = [] ∧ u = s
  else ∃ t, Segment rights c.base s (setupEvents c) t ∧ Loop rights c c.a.q.secondary t xs u

def Execution (rights : Rights) (c : Call) (s : Cpu) (tr : Report) (u : Cpu) :=
  ∃ a b d, Segment rights c.base s (beginEvents c) tr.1 ∧ SearchRun c tr.1 a ∧
    Segment rights c.base a (checkEvents c) b ∧ Body rights c b tr.2 d ∧ Segment rights c.base d (restoreEvents c) u

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = 0 ∧
  (result c s).2 (project c.a (byteView u.mem))

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.OnDisconnect.X86_64
