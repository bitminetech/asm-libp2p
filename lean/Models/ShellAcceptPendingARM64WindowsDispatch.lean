import Models.ShellAcceptPendingARM64WindowsOption
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


/-- Encode a successful reservation in the shell context and event list.
    Unknown address families retain the four cleared address words. -/
def publish (s : State) (q : Request) (d : Reply) (m : Memory) :=
  match reference .windows q d with
  | none => m
  | some out =>
    let write : Memory → Word → Word → Memory := Memory.write64
    let a := write m (dest s q+24) 0
    let b := write a (dest s q+32) 0
    let c := write b (dest s q+40) 0
    let clear := write c (dest s q+48) 0
    let peer := match ShellAddress.reference .windows d.peer with
      | none => clear
      | some _ => ShellAddress.ARM64.encode clear (dest s q+24) out.address
    let assigned := write peer (slotPtr s out.slot) out.token
    let sized := write assigned (dest s q) 56
    let tagged := write sized (dest s q+8) 1
    let body := write tagged (dest s q+16) out.token
    write body (events s+16) (word (q.count+56))

def Finished (b : Word) (s : State) (q : Request) (x : State) (expected : Memory) :=
  ∃ t, Single b x (exitTrace b s) t ∧ Preserved s t ∧ t.readReg64 .x0 = 0 ∧
    (∀ a, ¬stack s a → t.mem.cells a = expected.cells a) ∧
    (∀ a, ¬owned s q a → t.mem.cells a = s.mem.cells a)

def Report (b : Word) (s : State) (q : Request) (j : Nat) (d : Reply) (x : State) :=
  Unpublished s q x.mem ∧ sourceValue s x.mem = d.peer ∧
    ∃ u t y, Single b x (clearTrace b s (dest s q) ++ addressTrace b s) u ∧
      Converted b d.peer u t ∧ Single b t (recordTrace b s (slotPtr s j) (dest s q)) y ∧
      Finished b s q y (publish s q d x.mem)

def Decision (b : Word) (s : State) (q : Request) (j : Nat) (d : Reply) (v : State) :=
  Unpublished s q v.mem ∧
    ∃ x, Single b v (resultTrace b s) x ∧
      if failed d then Finished b s q x (publish s q d v.mem)
      else ∃ u, Single b x (optionTrace b s) u ∧ OptionReady b s d.result u ∧
        ∀ t, OptionReply q u t → Report b s q j d t

def Executed (b : Word) (s : State) (q : Request) :=
  ∃ v, Single b s (launchTrace b s q) v ∧
    match reserve q with
    | none => Finished b s q v s.mem
    | some j =>
      ∃ u, Single b v (acceptTrace b s) u ∧ Opened b s q u (Decision b s q j)

end Libp2p.ShellAcceptPending.ARM64.Windows
