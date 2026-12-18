import Models.ShellUdpReadX86_64MacOSConverted
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def finishRun (r : Rights) (τ : Word) (b : Word) (s : Cpu) (q : Request) (v : Cpu) (old : Mem) :=
  ∃ t, Single r b v (okTrace b s ++ leaveTrace b s) t ∧ Preserved s t ∧ t.regs.rax = 0 ∧
    (∀ x, ¬temporary τ s x → t.mem.read x = old.read x) ∧
    (∀ x, ¬owned τ s q x → t.mem.read x = s.mem.read x)

abbrev Continue := Cpu → Mem → Prop

def afterReceive (r : Rights) (b : Word) (s : Cpu) (p : Request) (d : Reply)
    (v : Cpu) (next : Continue) :=
  ∃ w, Single r b v (resultTrace b s) w ∧
    match d.sender with
    | none => next w v.mem
    | some src =>
      ∃ u t x, Single r b w (addressTrace b s) u ∧ Converted b src u t ∧
        Single r b t (testTrace b s) x ∧
        next x (translated s p (ShellAddress.reference .macos src) v.mem)

def receiveOne (r : Rights) (τ : Word) (b : Word) (s : Cpu) (q : Request) (p : Request) (d : Reply) (v : Cpu) (old : Mem) (next : Continue) :=
  ∃ u, Single r b v (roomTrace b s ++ (prepareTrace b s ++ receiveTrace b s)) u ∧
    Ready r b s q p u ∧
    ∀ t, Returned τ s p d u t →
      (∀ x, ¬temporary τ s x → ¬Region (buffer s p) d.bytes.length x → t.mem.read x = old.read x) ∧
      Copied s p d t.mem ∧ afterReceive r b s p d t next

/-- Append the fixed fields only after the address is valid. The sender
    occupies words 3 through 6 and the datagram starts at byte 64. -/
def append (s : Cpu) (p : Request) (n : Nat) (m : Mem) :=
  let ptr := events s + word p.cursor
  let put : Mem → Word → Word → Mem := (fun m => Mem.writeSize m .q)
  let a := put m ptr (word (size n))
  let b := put a (ptr+8) 24
  let c := put b (ptr+16) (word p.index)
  let d := put c (ptr+56) (word n)
  put d (events s+16) (word (p.count + size n))

def runLoop (r : Rights) (τ : Word) (b : Word) (s : Cpu) (q : Request) : Drain → Request → Continue
  | .full, _, v, old => ∃ w, Single r b v (roomTrace b s) w ∧ finishRun r τ b s q w old
  | .stopped d, p, v, old => receiveOne r τ b s q p d v old (finishRun r τ b s q)
  | .received d _ tail, p, v, old =>
    receiveOne r τ b s q p d v old (fun w m =>
      ∃ t, Single r b w (recordTrace b s (events s + word p.cursor)) t ∧
        runLoop r τ b s q tail (advance p d.bytes.length) t (append s p d.bytes.length m))

def Executed (r : Rights) (τ : Word) (b : Word) (s : Cpu) (q : Request) (read : Service) :=
  ∃ v, Single r b s (saveTrace b s ++ indexTrace b s q) v ∧
    runLoop r τ b s q (reference .macos q read) q v s.mem

end Libp2p.ShellUdpRead.X86_64.MacOS
