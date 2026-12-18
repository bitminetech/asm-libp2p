import Models.ShellListenX86_64MacOSNetwork
namespace Libp2p.ShellListen.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


instance (x : Word) : Decidable (rejected x) := by unfold rejected; infer_instance

def blank (s : Cpu) (m : Mem) :=
  let wr : Mem → Word → Word → Mem := (fun m => Mem.writeSize m .q)
  let m := wr m (result s+0) 0
  let m := wr m (result s+8) 0
  let m := wr m (result s+16) 0
  let m := wr m (result s+24) 0
  let m := wr m (result s+32) 0
  m

def publish (s : Cpu) (q : Request) (d : Response) (m : Mem) :=
  let out := reference .macos q d
  let wr : Mem → Word → Word → Mem := (fun m => Mem.writeSize m .q)
  match out.resource with
  | .install j fd =>
    let converted := match d with
      | .bound _ source => translated s (ShellAddress.reference .macos source) m
      | _ => m
    let table := wr converted (slotPtr s j) fd
    wr table (context s+32) (word (newCount q out))
  | _ => wr m (result s) out.error

def Finished (r : Rights) (b : Word) (s : Cpu) (q : Request) (x : Cpu) (d : Response) (before : Mem) :=
  (∀ a, ¬stack s a → ¬extra s q a → before.read a = (blank s s.mem).read a) ∧
  ∃ t, Single r b x (okTrace b s ++ leaveTrace b s) t ∧ Preserved s t ∧ t.regs.rax = 0 ∧
    (∀ a, ¬stack s a → t.mem.read a = (publish s q d before).read a) ∧
    (∀ a, ¬owned s q a → t.mem.read a = s.mem.read a)

def Fail (r : Rights) (b : Word) (s : Cpu) (q : Request) (d : Response) (x : Cpu) :=
  ∃ y, Single r b x (failureTrace b s) y ∧ Finished r b s q y d x.mem

def Cleanup (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (cause : Word → Response) (x : Cpu) :=
  DoLastError r b s q fd x fun v =>
  let err := v.mem.readSize .d q.errnoCell &&& 4294967295#64
  DoCloseSocket r b s q fd err v fun y => Fail r b s q (cause err) y

def Record (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (x : Cpu) :=
  let source := sourceValue s x.mem
  ∃ u t y, Single r b x (addressTrace b s) u ∧ Converted b source u t ∧
    Single r b t (installTrace b s (slotPtr s q.count)) y ∧
    Finished r b s q y (.bound fd source) x.mem

def ReadName (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (x : Cpu) :=
  DoLocalName r b s q fd x fun y =>
    ∃ t, Single r b y (localNameTestTrace b s) t ∧
      if rejected (y.regs.rax) then Cleanup r b s q fd (.nameError fd) t
      else Record r b s q fd t

def Listen (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (x : Cpu) :=
  DoListenSocket r b s q fd x fun y =>
    ∃ t, Single r b y (listenSocketTestTrace b s) t ∧
      if rejected (y.regs.rax) then Cleanup r b s q fd (.listenError fd) t
      else ReadName r b s q fd t

def Bind (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (x : Cpu) :=
  ∃ u t, Single r b x (sockaddrTrace b s) u ∧ Encoded b q u t ∧
    DoBindSocket r b s q fd t.mem t fun y =>
      ∃ z, Single r b y (bindSocketTestTrace b s) z ∧
        if rejected (y.regs.rax) then Cleanup r b s q fd (.bindError fd) z
        else Listen r b s q fd z

def Configure (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (x : Cpu) :=
  ∃ t, Single r b x (keepSocketTrace b s) t ∧
    DoListenOpt r b s q fd t fun y =>
      ∃ v, Single r b y (v6TestTrace b s) v ∧
        if q.address.family = 6 then DoV6 r b s q fd v (Bind r b s q fd)
        else Bind r b s q fd v

def Decision (r : Rights) (b : Word) (s : Cpu) (q : Request) (fd : Word) (x : Cpu) :=
  ∃ v, Single r b x (openedTrace b s) v ∧
    if 2^63 ≤ fd.toNat then
      ∃ t, Single r b v (openFailedTrace b s) t ∧ Fail r b s q (.openError (-fd)) t
    else Configure r b s q fd v

def Begin (r : Rights) (b : Word) (s : Cpu) (q : Request) (x : Cpu) :=
  ∃ v, Single r b x (familyTestTrace b s ++ (if q.address.family = 6 then ipv6Trace b s else [])) v ∧
    ∃ u, Single r b v (openSocketTrace b s) u ∧ Opened r b s q u (Decision r b s q)

def Executed (r : Rights) (b : Word) (s : Cpu) (q : Request) :=
  ∃ v, Single r b s (saveTrace b s ++ resultPtrTrace b s ++ clearTrace b s ++ capacityTrace b s) v ∧
    if 4 ≤ q.count then Fail r b s q (.openError (invalid .macos)) v
    else Begin r b s q v

end Libp2p.ShellListen.X86_64.MacOS
