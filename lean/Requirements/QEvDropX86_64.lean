import Models.QEvDropX86_64
import Requirements.CopyX86_64Equal
import Proofs.MplexHeader
import Models.VarintLengthX86_64Trace

namespace Libp2p.QEvDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open VarintPut.X86_64 (Observation Within)
open Copy.X86_64 (Access byteView quiet)
open VarintLength.X86_64 (ambient applyStateWrites)

def stateAddress (s : Cpu) : Val := s.regs.rdi
def inputAddress (s : Cpu) : Val := s.regs.rsi
def frame (s : Cpu) : Val := s.regs.rsp - 80
def slot (s : Cpu) (offset : Nat) : Val := frame s + BitVec.ofNat 64 offset
def partAddress (s : Cpu) : Val := stateAddress s + 24
def countAddress (s : Cpu) : Val := stateAddress s + 16
def site (base : Val) (i : Nat) : Val := base + BitVec.ofNat 64 offsets[i]!
def returnedTo (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def scanHeaders (mem : Mem) (part : Val) (cursor : Nat) : Events → Prop
  | [] => True
  | record :: rest =>
    mem.readSize .q (part + BitVec.ofNat 64 cursor) = BitVec.ofNat 64 record.length ∧
      scanHeaders mem part (cursor + record.length) rest

structure Entry (base : Val) (s : Cpu) (records : Events) (accepted : Nat) : Prop where
  valid : accepts records
  acceptedFits : accepted < 2^64
  wrapper : HasImage base s.mem
  leaf : Copy.X86_64.ImageLoaded (callee base) s.mem
  running : s.ms = none
  pc : s.rip = base
  stackAligned : s.regs.rsp.toNat % 16 = 8
  frameExtent : 80 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat + 8 < 2^64
  stateAligned : (stateAddress s).toNat % 8 = 0
  inputAligned : (inputAddress s).toNat % 8 = 0
  stateExtent : (stateAddress s).toNat + (partOffset + capacity) < 2^64
  inputExtent : (inputAddress s).toNat + 8 < 2^64
  frameCanonical : ∀ i : Fin 88, canonical (slot s i.val) = true
  stateCanonical : ∀ i : Fin (partOffset + capacity),
    canonical (stateAddress s + BitVec.ofNat 64 i.val) = true
  inputCanonical : canonical (inputAddress s) = true
  sitesCanonical : ∀ i : Fin 26, canonical (site base i.val) = true
  leafCanonical : ∀ i : Copy.X86_64.Site, canonical (Copy.X86_64.sitePC (callee base) i) = true
  returnCanonical : canonical (returnedTo s) = true
  inputValue : s.mem.readSize .q (inputAddress s) = BitVec.ofNat 64 accepted
  sizeValue : s.mem.readSize .q (stateAddress s) = BitVec.ofNat 64 (partOffset + capacity)
  offsetValue : s.mem.readSize .q (stateAddress s + 8) = BitVec.ofNat 64 partOffset
  countValue : s.mem.readSize .q (countAddress s) = BitVec.ofNat 64 (byteCount records)
  headers : scanHeaders s.mem (partAddress s) 0 records
  bytesMatch : ∀ i : Fin (encoded records).length,
    s.mem.read (partAddress s + BitVec.ofNat 64 i.val) = (encoded records)[i.val].toBitVec
  stateFrame : Disjoint (stateAddress s) (partOffset + capacity) (frame s) 88
  inputFrame : Disjoint (inputAddress s) 8 (frame s) 88
  inputState : Disjoint (inputAddress s) 8 (stateAddress s) (partOffset + capacity)
  wrapperFrame : Disjoint base image.length (frame s) 88
  leafFrame : Disjoint (callee base) Copy.X86_64.image.length (frame s) 88
  stateWrapper : Disjoint (stateAddress s) (partOffset + capacity) base image.length
  stateLeaf : Disjoint (stateAddress s) (partOffset + capacity) (callee base) Copy.X86_64.image.length
  inputWrapper : Disjoint (inputAddress s) 8 base image.length
  inputLeaf : Disjoint (inputAddress s) 8 (callee base) Copy.X86_64.image.length
  imagesApart : Disjoint base image.length (callee base) Copy.X86_64.image.length
  returnOutside : ¬Span base image.length (returnedTo s) ∧
    ¬Span (callee base) Copy.X86_64.image.length (returnedTo s)

def observed (s : Cpu) (op : Instr) : Observation :=
  match op.op with
  | .bin .add .q (.reg .rcx) (.mem ea) =>
    ⟨s.rip, op.len, some (ea.addr s (s.rip + BitVec.ofNat 64 op.len), 8), none⟩
  | .call (.rel _) => ⟨s.rip, op.len, none, some (s.regs.rsp - 8, 8)⟩
  | _ => VarintPut.X86_64.observe s op

inductive Step (base : Val) : Cpu → Cpu → Observation → Prop
  | caller {s : Cpu} (i : Fin 26) (live : s.ms = none) (pc : s.rip = site base i.val)
      (fetched : fetch base s = some instructions[i.val]!) :
    Step base s (step instructions[i.val]! s) (observed s instructions[i.val]!)
  | copy {s : Cpu} (i : Copy.X86_64.Site) (live : s.ms = none)
      (pc : s.rip = Copy.X86_64.sitePC (callee base) i)
      (fetched : Copy.X86_64.fetch (callee base) s = some Copy.X86_64.instructions[i.val]!) :
    Step base s (step Copy.X86_64.instructions[i.val]! s) (VarintPut.X86_64.observe s Copy.X86_64.instructions[i.val]!)

inductive Retires (base : Val) : List Observation → Cpu → Cpu → Prop
  | done : Retires base [] s s
  | next : Step base s t event → Retires base tail t u → Retires base (event :: tail) s u

abbrev PeerWrite := Val × BitVec 8

inductive Interleaves (base : Val) : Cpu → List Observation → List (List PeerWrite) → Cpu → Prop
  | done (s : Cpu) (tail : List PeerWrite) : Interleaves base s [] [tail] (applyStateWrites s tail)
  | cpu {s t u : Cpu} {event : Observation} {trace : List Observation} {batch : List PeerWrite}
      {slots : List (List PeerWrite)} : Step base (applyStateWrites s batch) t event →
      Interleaves base t trace slots u → Interleaves base s (event :: trace) (batch :: slots) u

def event (base : Val) (idx : Nat) (access : Access) : Observation :=
  ⟨site base idx, instructions[idx]!.len, access.1, access.2⟩

def setupTrace (base : Val) (s : Cpu) : List Observation :=
  [event base 0 quiet, event base 1 (some (inputAddress s, 8), none),
    event base 2 (some (countAddress s, 8), none), event base 3 quiet]

def scanTrace (base part : Val) (cursor : Nat) : Events → Nat → List Observation
  | _, 0 => [event base 4 quiet, event base 5 quiet]
  | [], _ + 1 => [event base 4 quiet, event base 5 quiet, event base 6 quiet, event base 7 quiet]
  | record :: rest, n + 1 => [event base 4 quiet, event base 5 quiet, event base 6 quiet,
      event base 7 quiet, event base 8 (some (part + BitVec.ofNat 64 cursor, 8), none),
      event base 9 quiet, event base 10 quiet] ++ scanTrace base part (cursor + record.length) rest n

def prepareTrace (base : Val) (s : Cpu) : List Observation :=
  (List.range 13).map fun off =>
    let i := off + 11
    event base i (none, match i with
      | 12 => some (countAddress s, 8)
      | 14 => some (slot s 8, 8)
      | 15 => some (slot s 16, 8)
      | 16 => some (slot s 24, 8)
      | 17 => some (slot s 32, 8)
      | 18 => some (slot s 40, 8)
      | 19 => some (slot s 48, 8)
      | 23 => some (slot s 0, 8)
      | _ => none)

def wordJob (records : Events) (accepted : Nat) : Copy.WordJob :=
  let job := copyJob records accepted
  ⟨BitVec.ofNat 64 job.mode, BitVec.ofNat 64 job.sourceExtent, BitVec.ofNat 64 job.stateExtent,
    BitVec.ofNat 64 job.sourceOffset, BitVec.ofNat 64 job.destinationOffset, BitVec.ofNat 64 job.count⟩

def copyTrace (base : Val) (s : Cpu) (records : Events) (accepted : Nat) : List Observation :=
  let job := wordJob records accepted
  let count := job.count
  let src := partAddress s + BitVec.ofNat 64 (removed records accepted)
  let dst := partAddress s
  let path := Copy.X86_64.validationSites job ++ Copy.X86_64.outcomeSites (0, some (src, dst, count))
  let accesses := (Copy.X86_64.validationSites job).map (Copy.X86_64.descriptorAccess (slot s 8)) ++
    Copy.X86_64.outcomeAccess (slot s 0) (0, some (src, dst, count))
  (path.zip accesses).map fun (i, access) =>
    ⟨Copy.X86_64.sitePC (callee base) i, Copy.X86_64.instructions[i.val]!.len, access.1, access.2⟩

def returnTrace (base : Val) (s : Cpu) : List Observation :=
  [event base 24 quiet, event base 25 (some (s.regs.rsp, 8), none)]

def trace (base : Val) (s : Cpu) (records : Events) (accepted : Nat) : List Observation :=
  setupTrace base s ++ scanTrace base (partAddress s) 0 records accepted ++ prepareTrace base s ++
    copyTrace base s records accepted ++ returnTrace base s

def referenceMatch (s t : Cpu) (records : Events) (accepted : Nat) : Prop :=
  t.regs.rax = 0 ∧ ∀ address < 2^64, ¬Span (frame s) 80 (BitVec.ofNat 64 address) →
    byteView t.mem address = resultMemory (byteView s.mem) (stateAddress s).toNat records accepted address

def ABI (s t : Cpu) : Prop :=
  t.regs.rsp = s.regs.rsp + 8 ∧ t.rip = returnedTo s ∧ t.ms = s.ms ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

def accessAllowed (s : Cpu) (records : Events) (accepted : Nat) (o : Observation) : Prop :=
  Within (fun address => Span (frame s) 88 address ∨ Span (inputAddress s) 8 address ∨
    Span (stateAddress s) (partOffset + capacity) address)
    (fun address => Span (frame s) 80 address ∨ Span (countAddress s) 8 address ∨
      Span (partAddress s) (byteCount (remaining records accepted)) address) o

end Libp2p.QEvDrop.X86_64
