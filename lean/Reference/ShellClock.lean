namespace Libp2p.ShellClock

abbrev Word := BitVec 64
abbrev word := BitVec.ofNat 64

def monotonic (seconds nanos : Word) := seconds * 1000000 + nanos / 1000
def darwinUs (nanos : Word) := nanos / 1000
def darwinUnix (nanos : Word) := nanos / 1000000000
def windowsUs (counter frequency : Word) :=
  word (counter.toNat * 1000000 / frequency.toNat)
def windowsUnix (filetime : Word) := (filetime - 116444736000000000) / 10000000

structure Tick where
  micros : Word
  epoch : Word
  random : Fin 32 → BitVec 8

def Tick.now (t : Tick) := t.micros / 1000

def status (out : Option Tick) : Word := if out.isSome then 0 else 8

def sample (us epoch : Word) (entropy : Option (Fin 32 → BitVec 8)) : Option Tick :=
  entropy.map fun bytes => ⟨us,epoch,bytes⟩

def LowZero (x : Word) := x.setWidth 32 = 0#32
instance (x : Word) : Decidable (LowZero x) := inferInstanceAs (Decidable (x.setWidth 32 = 0#32))

/-- Each sample is supplied by its own OS operation. Fields of unissued calls
    and output words of failed calls are unconstrained and ignored. -/
structure Samples where
  first : Word
  second : Word
  sec : Word
  nano : Word
  realtime : Word
  entropy : Word
  bytes : Fin 32 → BitVec 8

structure CounterRange (c f : Word) : Prop where
  positive : 0 < f.toNat
  fraction : f.toNat * 1000000 < 2^64
  scaled : c.toNat * 1000000 / f.toNat < 2^64

def linuxTick (q : Samples) : Option Tick :=
  if q.first = 0 ∧ q.second = 0 ∧ q.entropy = 32 then
    some ⟨monotonic q.sec q.nano, q.realtime, q.bytes⟩ else none

def darwinTick (q : Samples) : Option Tick :=
  if q.first ≠ 0 ∧ q.second ≠ 0 ∧ LowZero q.entropy then
    some ⟨darwinUs q.first, darwinUnix q.second, q.bytes⟩ else none

def windowsTick (q : Samples) : Option Tick :=
  if ¬LowZero q.first ∧ ¬LowZero q.second ∧ LowZero q.entropy then
    some ⟨windowsUs q.sec q.nano, windowsUnix q.realtime, q.bytes⟩ else none

end Libp2p.ShellClock
