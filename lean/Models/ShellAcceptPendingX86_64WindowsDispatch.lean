import Models.ShellAcceptPendingX86_64WindowsOption
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


/-- Encode a successful reservation in the shell context and event list.
    Unknown address families retain the four cleared address words. -/
def publish (s : Cpu) (q : Request) (d : Reply) (m : Mem) :=
  match reference .windows q d with
  | none => m
  | some out =>
    let write : Mem → Word → Word → Mem := (fun m => Mem.writeSize m .q)
    let a := write m (dest s q+24) 0
    let b := write a (dest s q+32) 0
    let c := write b (dest s q+40) 0
    let clear := write c (dest s q+48) 0
    let peer := match ShellAddress.reference .windows d.peer with
      | none => clear
      | some _ => ShellAddress.X86_64.encode clear (dest s q+24) out.address
    let assigned := write peer (slotPtr s out.slot) out.token
    let sized := write assigned (dest s q) 56
    let tagged := write sized (dest s q+8) 1
    let body := write tagged (dest s q+16) out.token
    write body (events s+16) (word (q.count+56))

def Finished (r : Rights) (b : Word) (s : Cpu) (q : Request) (x : Cpu) (expected : Mem) :=
  ∃ t, Single r b x (exitTrace b s) t ∧ Preserved s t ∧ t.regs.rax = 0 ∧
    (∀ a, ¬stack s a → t.mem.read a = expected.read a) ∧
    (∀ a, ¬owned s q a → t.mem.read a = s.mem.read a)

def Report (r : Rights) (b : Word) (s : Cpu) (q : Request) (j : Nat) (d : Reply) (x : Cpu) :=
  Unpublished s q x.mem ∧ sourceValue s x.mem = d.peer ∧
    ∃ u t y, Single r b x (clearTrace b s (dest s q) ++ addressTrace b s) u ∧
      Converted b d.peer u t ∧ Single r b t (recordTrace b s (slotPtr s j) (dest s q)) y ∧
      Finished r b s q y (publish s q d x.mem)

def Decision (r : Rights) (b : Word) (s : Cpu) (q : Request) (j : Nat) (d : Reply) (v : Cpu) :=
  Unpublished s q v.mem ∧
    ∃ x, Single r b v (resultTrace b s) x ∧
      if failed d then Finished r b s q x (publish s q d v.mem)
      else ∃ u, Single r b x (optionTrace b s) u ∧ OptionReady r b s d.result u ∧
        ∀ t, OptionReply q u t → Report r b s q j d t

def Executed (r : Rights) (b : Word) (s : Cpu) (q : Request) :=
  ∃ v, Single r b s (launchTrace b s q) v ∧
    match reserve q with
    | none => Finished r b s q v s.mem
    | some j =>
      ∃ u, Single r b v (acceptTrace b s) u ∧ Opened r b s q u (Decision r b s q j)

end Libp2p.ShellAcceptPending.X86_64.Windows
