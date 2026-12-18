import Models.ShellUdpReadARM64MacOSConverted
namespace Libp2p.ShellUdpRead.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def finishRun (τ : Word) (b : Word) (s : State) (q : Request) (v : State) (old : Memory) :=
  ∃ t, Single b v (okTrace b s ++ leaveTrace b s) t ∧ Preserved s t ∧ t.readReg64 .x0 = 0 ∧
    (∀ x, ¬temporary τ s x → t.mem.cells x = old.cells x) ∧
    (∀ x, ¬owned τ s q x → t.mem.cells x = s.mem.cells x)

abbrev Continue := State → Memory → Prop

def afterReceive (b : Word) (s : State) (p : Request) (d : Reply)
    (v : State) (next : Continue) :=
  ∃ w, Single b v (resultTrace b s) w ∧
    match d.sender with
    | none => next w v.mem
    | some src =>
      ∃ u t x, Single b w (addressTrace b s) u ∧ Converted b src u t ∧
        Single b t (testTrace b s) x ∧
        next x (translated s p (ShellAddress.reference .macos src) v.mem)

def receiveOne (τ : Word) (b : Word) (s : State) (q : Request) (p : Request) (d : Reply) (v : State) (old : Memory) (next : Continue) :=
  ∃ u, Single b v (roomTrace b s ++ (prepareTrace b s ++ receiveTrace b s)) u ∧
    Ready b s q p u ∧
    ∀ t, Returned τ s p d u t →
      (∀ x, ¬temporary τ s x → ¬Contains (buffer s p) d.bytes.length x → t.mem.cells x = old.cells x) ∧
      Copied s p d t.mem ∧ afterReceive b s p d t next

/-- Append the fixed fields only after the address is valid. The sender
    occupies words 3 through 6 and the datagram starts at byte 64. -/
def append (s : State) (p : Request) (n : Nat) (m : Memory) :=
  let ptr := events s + word p.cursor
  let put : Memory → Word → Word → Memory := Memory.write64
  let a := put m ptr (word (size n))
  let b := put a (ptr+8) 24
  let c := put b (ptr+16) (word p.index)
  let d := put c (ptr+56) (word n)
  put d (events s+16) (word (p.count + size n))

def runLoop (τ : Word) (b : Word) (s : State) (q : Request) : Drain → Request → Continue
  | .full, _, v, old => ∃ w, Single b v (roomTrace b s) w ∧ finishRun τ b s q w old
  | .stopped d, p, v, old => receiveOne τ b s q p d v old (finishRun τ b s q)
  | .received d _ tail, p, v, old =>
    receiveOne τ b s q p d v old (fun w m =>
      ∃ t, Single b w (recordTrace b s (events s + word p.cursor)) t ∧
        runLoop τ b s q tail (advance p d.bytes.length) t (append s p d.bytes.length m))

def Executed (τ : Word) (b : Word) (s : State) (q : Request) (read : Service) :=
  ∃ v, Single b s (saveTrace b s ++ indexTrace b s q) v ∧
    runLoop τ b s q (reference .macos q read) q v s.mem

end Libp2p.ShellUdpRead.ARM64.MacOS
