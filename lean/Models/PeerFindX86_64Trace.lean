import Models.PeerFindX86_64Lookup

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation)

def pcEvent (pc : Val) (n : Nat) : Observation := ⟨pc, n, none, none⟩

def readEvent (pc : Val) (n : Nat) (a : Val) (k : Nat := 8) : Observation :=
  ⟨pc, n, some (a,k), none⟩

def writeEvent (pc : Val) (n : Nat) (a : Val) : Observation :=
  ⟨pc, n, none, some (a,8)⟩

def headerEvents (base size node : Val) : List Observation :=
  [pcEvent (base + 10) 4, pcEvent (base + 14) 3, pcEvent (base + 17) 3,
   readEvent (base + 20) 3 size, pcEvent (base + 23) 3,
   readEvent (base + 26) 7 (node + 1328), pcEvent (base + 33) 3,
   readEvent (base + 36) 7 (node + 1336)]

def prepareEvents (base row : Val) : List Observation :=
  [pcEvent (base + 60) 5, readEvent (base + 65) 5 (row + 16),
   pcEvent (base + 70) 3, pcEvent (base + 73) 3]

def advanceEvents (base : Val) : List Observation :=
  [pcEvent (base + 167) 7, pcEvent (base + 174) 3, pcEvent (base + 177) 5]

def foundEvents (base : Val) : List Observation :=
  [pcEvent (base + 159) 3, pcEvent (base + 162) 3, pcEvent (base + 165) 2]

def descriptorEvents (base top : Val) : List Observation :=
  [writeEvent (base + 76) 9 (top + 48),
   writeEvent (base + 85) 9 (top + 32),
   writeEvent (base + 94) 9 (top + 40),
   writeEvent (base + 103) 9 (top + 56),
   writeEvent (base + 112) 5 (top + 64),
   writeEvent (base + 117) 5 (top + 72),
   writeEvent (base + 122) 9 (top + 80)]

def spillEvents (base top : Val) : List Observation :=
  [writeEvent base 1 (top - 8),
   writeEvent (base + 1) 1 (top - 16),
   writeEvent (base + 2) 2 (top - 24),
   writeEvent (base + 4) 2 (top - 32),
   writeEvent (base + 6) 2 (top - 40),
   writeEvent (base + 8) 2 (top - 48)]

def invokeEvents (base : Val) : List Observation :=
  [pcEvent (base + 131) 3, pcEvent (base + 134) 5, pcEvent (base + 139) 5]

def restoreEvents (base p : Val) : List Observation :=
  [readEvent (base + 193) 2 (p + 0#64),
   readEvent (base + 195) 2 (p + 8#64),
   readEvent (base + 197) 2 (p + 16#64),
   readEvent (base + 199) 2 (p + 24#64),
   readEvent (base + 201) 1 (p + 32#64),
   readEvent (base + 202) 1 (p + 40#64),
   readEvent (base + 203) 1 (p + 48#64)]

def finishEvents (base out sp : Val) : List Observation :=
  [writeEvent (base + 184) 3 out, pcEvent (base + 187) 2, pcEvent (base + 189) 4] ++
    restoreEvents base (sp + 104)

def stageEvents (base sp row : Val) : List Observation :=
  prepareEvents base row ++ descriptorEvents base sp ++ invokeEvents base ++
    [writeEvent (base + 144) 5 (sp - 8)]

structure Targets (base : Val) : Prop extends CodeAddresses base where
  again : canonical (base + 43#64) = true
  skip : canonical (base + 167#64) = true
  miss : canonical (base + 182#64) = true
  done : canonical (base + 184#64) = true

def inspectEvents (base row : Val) : List Observation :=
  [pcEvent (base + 43) 3, pcEvent (base + 46) 6,
    readEvent (base + 52) 6 (row + 4) 4, pcEvent (base + 58) 2]

def decideEvents (base sp : Val) : List Observation :=
  [readEvent (base + 149) 5 (sp + 80), pcEvent (base + 154) 3, pcEvent (base + 157) 2]

def Attempt (base sp row query : Val) (id : PeerID) (e : Entry) (events : List Observation) : Prop :=
  if e.occupancy = 0#32 then events = inspectEvents base row
  else ∃ inner, InnerTrace base sp (row + 24) query e.id.length id.length inner ∧
    events = inspectEvents base row ++ (stageEvents base sp row ++ inner) ++ decideEvents base sp

def noMatch (base : Val) : List Observation :=
  [pcEvent (base + 43) 3, pcEvent (base + 46) 6, pcEvent (base + 182) 2]

def LoopTrace (base sp q : Val) (id : PeerID) :
    Val → List Entry → List Observation → Prop
  | _, [], log => log = noMatch base
  | row, e :: es, log => ∃ a, Attempt base sp row q id e a ∧
      if qualifies id e then log = a ++ foundEvents base
      else ∃ tail, LoopTrace base sp q id (row + 184) es tail ∧ log = a ++ advanceEvents base ++ tail

def idLength (id : PeerID) : Val := BitVec.ofNat 64 id.length

end Libp2p.PeerFind.X86_64
