import Models.ShellListenARM64WindowsNetwork
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


instance (x : Word) : Decidable (rejected x) := by unfold rejected; infer_instance

def blank (s : State) (m : Memory) :=
  let wr : Memory → Word → Word → Memory := Memory.write64
  let m := wr m (result s+0) 0
  let m := wr m (result s+8) 0
  let m := wr m (result s+16) 0
  let m := wr m (result s+24) 0
  let m := wr m (result s+32) 0
  m

def publish (s : State) (q : Request) (d : Response) (m : Memory) :=
  let out := reference .windows q d
  let wr : Memory → Word → Word → Memory := Memory.write64
  match out.resource with
  | .install j fd =>
    let converted := match d with
      | .bound _ source => translated s (ShellAddress.reference .windows source) m
      | _ => m
    let table := wr converted (slotPtr s j) fd
    wr table (context s+32) (word (newCount q out))
  | _ => wr m (result s) out.error

def Finished (b : Word) (s : State) (q : Request) (x : State) (d : Response) (before : Memory) :=
  (∀ a, ¬stack s a → ¬extra s q a → before.cells a = (blank s s.mem).cells a) ∧
  ∃ t, Single b x (okTrace b s ++ leaveTrace b s) t ∧ Preserved s t ∧ t.readReg64 .x0 = 0 ∧
    (∀ a, ¬stack s a → t.mem.cells a = (publish s q d before).cells a) ∧
    (∀ a, ¬owned s q a → t.mem.cells a = s.mem.cells a)

def Fail (b : Word) (s : State) (q : Request) (d : Response) (x : State) :=
  ∃ y, Single b x (failureTrace b s) y ∧ Finished b s q y d x.mem

def Cleanup (b : Word) (s : State) (q : Request) (fd : Word) (cause : Word → Response) (x : State) :=
  DoLastError b s q fd x fun v =>
  let err := ((v.readReg64 .x0).setWidth 32).setWidth 64
  DoCloseSocket b s q fd err v fun y => Fail b s q (cause err) y

def Record (b : Word) (s : State) (q : Request) (fd : Word) (x : State) :=
  let source := sourceValue s x.mem
  ∃ u t y, Single b x (addressTrace b s) u ∧ Converted b source u t ∧
    Single b t (installTrace b s (slotPtr s q.count)) y ∧
    Finished b s q y (.bound fd source) x.mem

def ReadName (b : Word) (s : State) (q : Request) (fd : Word) (x : State) :=
  DoLocalName b s q fd x fun y =>
    ∃ t, Single b y (localNameTestTrace b s) t ∧
      if rejected (y.readReg64 .x0) then Cleanup b s q fd (.nameError fd) t
      else Record b s q fd t

def Listen (b : Word) (s : State) (q : Request) (fd : Word) (x : State) :=
  DoListenSocket b s q fd x fun y =>
    ∃ t, Single b y (listenSocketTestTrace b s) t ∧
      if rejected (y.readReg64 .x0) then Cleanup b s q fd (.listenError fd) t
      else ReadName b s q fd t

def Bind (b : Word) (s : State) (q : Request) (fd : Word) (x : State) :=
  ∃ u t, Single b x (sockaddrTrace b s) u ∧ Encoded b q u t ∧
    DoBindSocket b s q fd t.mem t fun y =>
      ∃ z, Single b y (bindSocketTestTrace b s) z ∧
        if rejected (y.readReg64 .x0) then Cleanup b s q fd (.bindError fd) z
        else Listen b s q fd z

def Configure (b : Word) (s : State) (q : Request) (fd : Word) (x : State) :=
  ∃ t, Single b x (keepSocketTrace b s) t ∧
    DoListenOpt b s q fd t fun y =>
      ∃ v, Single b y (v6TestTrace b s) v ∧
        if q.address.family = 6 then DoV6 b s q fd v (Bind b s q fd)
        else Bind b s q fd v

def Decision (b : Word) (s : State) (q : Request) (fd : Word) (x : State) :=
  ∃ v, Single b x (openedTrace b s) v ∧
    if 2^63 ≤ fd.toNat then
      ∃ t, Single b v (openFailedTrace b s) t ∧ Fail b s q (.openError (-fd)) t
    else Configure b s q fd v

def Begin (b : Word) (s : State) (q : Request) (x : State) :=
  ∃ v, Single b x (familyTestTrace b s ++ (if q.address.family = 6 then ipv6Trace b s else [])) v ∧
    ∃ u, Single b v (openSocketTrace b s) u ∧ Opened b s q u (Decision b s q)

def Executed (b : Word) (s : State) (q : Request) :=
  ∃ v, Single b s (saveTrace b s ++ resultPtrTrace b s ++ clearTrace b s ++ capacityTrace b s) v ∧
    if 4 ≤ q.count then Fail b s q (.openError (invalid .windows)) v
    else Begin b s q v

end Libp2p.ShellListen.ARM64.Windows
