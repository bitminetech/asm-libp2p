import Models.StreamAppendRISCV64
import Requirements.QEventRISCV64
import Reference.StreamAppend
import Proofs.VarintLengthRISCV64Concurrency

noncomputable section

namespace Libp2p.StreamAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Profile Observation granulesAt word)

def volatile : Register → Bool
  | .PC | .nextPC | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def reads (i : Input) : List Address :=
  [i.query, address i.query 8, address i.slot tailOffset, address i.slot bytesOffset,
    address (i.state + i.incoming.offset) lengthOffset]

structure Call where
  base : Address
  stop : Address
  input : Input

structure Entry (c : Call) (p : Placement) (s : Machine) : Prop where
  wellFormed : c.input.Valid
  pc : s.regs.get? .PC = some c.base
  returnPC : s.regs.get? .x1 = some c.stop
  state : s.regs.get? .x10 = some c.input.state
  query : s.regs.get? .x11 = some c.input.query
  words : c.input.read = word p s
  image : ImageMapped (p.view s) c.base
  codeValid : (⟨c.base, executableExtent⟩ : Region).Valid
  stackAligned : ∃ sp : Address, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  returnExecutable : p.executable c.stop
  returnEven : Sail.BitVec.access c.stop 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.stop
  even : c.base.toNat % 2 = 0
  profile : ∀ t, Stable p s t → Profile t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span ⟨c.base, executableExtent⟩ a n → ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a ∈ reads c.input,
    ReadAt (p.view t) t a (p.physical a) 8 (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a ∈ reads c.input,
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ w ∈ writes c.input,
    VarintLength.RISCV64.OrdinaryWordWrite t w.1 (p.physical w.1)
  contiguous : ∀ w ∈ writes c.input, ∀ j < 8,
    p.physical (address w.1 j) = address (p.physical w.1) j
  ordinary : ∀ w ∈ writes c.input, ∀ j < 8, p.ordinary (address (p.physical w.1) j)
  unaliased : ∀ j k, j < c.input.extent → k < c.input.extent →
    p.physical (address c.input.state j) = p.physical (address c.input.state k) → j = k
  separate : ∀ j < c.input.extent,
    (∀ k < executableExtent, p.physical (address c.input.state j) ≠ p.physical (address c.base k)) ∧
    (∀ k < 16, p.physical (address c.input.state j) ≠ p.physical (address c.input.query k)) ∧
    (∀ k < 2, p.physical (address c.input.state j) ≠ p.physical (address c.stop k))

def sitePC (c : Call) (site : Fin 18) : Address := address c.base (siteAt site).offset

def route (c : Call) : List (Fin 18) :=
  [0,1,2,3,4,5,6,7,8] ++ (if c.input.queue.isEmpty then [9,10] else [11,12]) ++ [13,14,15,16,17]

def data (i : Input) (n : Nat) : Option (Bool × Address × Nat) :=
  match n with
  | 0 => some (false,i.query,8)
  | 1 => some (false,address i.query 8,8)
  | 4 => some (false,address i.slot tailOffset,8)
  | 5 => some (false,address i.slot bytesOffset,8)
  | 6 => some (false,address (i.state + i.incoming.offset) lengthOffset,8)
  | 9 | 12 => some (true,updatedLink i,8)
  | 13 => some (true,address i.slot tailOffset,8)
  | 15 => some (true,address i.slot bytesOffset,8)
  | _ => none

def expectedEvent (c : Call) (n : Fin 18) : Observation :=
  ⟨sitePC c n, granulesAt (sitePC c n) (siteAt n).encoding, data c.input n.val⟩


def observe (c : Call) (n : Fin 18) (s : Machine) : Observation :=
  let pc := sitePC c n
  ⟨pc, granulesAt pc (siteAt n).encoding, match n.val with
   | 0 => (s.regs.get? .x11).map fun a => (false,a,8)
   | 1 => (s.regs.get? .x11).map fun a => (false,address a 8,8)
   | 4 => (s.regs.get? .x12).map fun a => (false,address a tailOffset,8)
   | 5 => (s.regs.get? .x12).map fun a => (false,address a bytesOffset,8)
   | 6 => (s.regs.get? .x15).map fun a => (false,address a lengthOffset,8)
   | 9 => (s.regs.get? .x12).map fun a => (true,address a headOffset,8)
   | 12 => (s.regs.get? .x13).map fun a => (true,a,8)
   | 13 => (s.regs.get? .x12).map fun a => (true,address a tailOffset,8)
   | 15 => (s.regs.get? .x12).map fun a => (true,address a bytesOffset,8)
   | _ => none⟩

def trace (c : Call) : List Observation := (route c).map (expectedEvent c)

def prepared (c : Call) (n : Fin 18) (s : Machine) : Machine :=
  put s .nextPC (address (sitePC c n) (siteAt n).encoding.width)

structure Step (c : Call) (event : Observation) (s t : Machine) : Prop where
  execution : ∃ n : Fin 18, s.regs.get? .PC ≠ some c.stop ∧
    s.regs.get? .PC = some (sitePC c n) ∧
    (fetch ()).run s = .ok (Encoding.fetchResult (siteAt n).encoding) s ∧
    (siteAt n).encoding.decode.run s = .ok (siteAt n).instr s ∧
    (retireDecoded (siteAt n).encoding.width (siteAt n).instr).run s = .ok true t ∧
    event = observe c n s

inductive Retires (c : Call) : List Observation → Machine → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.stop) : Retires c [] s s
  | next : Step c event s t → Retires c events t u → Retires c (event :: events) s u

open VarintLength.RISCV64 (applyPeerWrites patchByte patchWord)

def PeerSafe (c : Call) (p : Placement) (peer : Address) : Prop :=
  p.ordinary peer ∧
  (∀ i < executableExtent, p.physical (address c.base i) ≠ peer) ∧
  (∀ i < c.input.extent, p.physical (address c.input.state i) ≠ peer) ∧
  (∀ i < 16, p.physical (address c.input.query i) ≠ peer) ∧
  (∀ i < 2, p.physical (address c.stop i) ≠ peer)

def referenceState (i : Input) (p : Placement) (s : Machine) : Machine :=
  (writes i).foldl (fun t (a,v) => patchWord t (p.physical a) v) s

inductive ClosedExecution (c : Call) (safe : Address → Prop) :
    Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.stop) :
      ClosedExecution c safe s [] s
  | next {s t u : Machine} {event : Observation} {events : List Observation}
      (step : ∀ writes, (∀ w ∈ writes, safe w.1) →
        Step c event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : ClosedExecution c safe t events u) :
      ClosedExecution c safe s (event :: events) u

inductive Interleaves (c : Call) (safe : Address → Prop) :
    Machine → List Observation → Machine → Prop
  | done (s : Machine) (returned : s.regs.get? .PC = some c.stop) :
      Interleaves c safe s [] s
  | cpu {s t u : Machine} {event : Observation} {events : List Observation}
      (step : Step c event s t) (rest : Interleaves c safe t events u) :
      Interleaves c safe s (event :: events) u
  | peer {s t : Machine} {events : List Observation} (a : Address) (b : BitVec 8)
      (allowed : safe a) (rest : Interleaves c safe (patchByte s a b) events t) :
      Interleaves c safe s events t

def Loan (c : Call) (p : Placement) (a : Address) : Prop :=
  ∃ w ∈ writes c.input, ∃ j < 8, a = address (p.physical w.1) j

def Public (i j : Input) : Prop :=
  i.state = j.state ∧ i.query = j.query ∧ i.stream = j.stream ∧
    i.incoming.offset = j.incoming.offset ∧ i.queue.isEmpty = j.queue.isEmpty ∧
    last i.queue = last j.queue

def timingSafe : instruction → Bool
  | .LOAD (_,_,_,false,8) | .STORE (_,_,_,8) | .BTYPE (_,_,_,.BNE) |
    .RTYPE (_,_,_,.ADD) | .ITYPE (_,_,_,.ADDI) | .JAL (_, .Regidx 0) |
    .JALR (0, .Regidx 1, .Regidx 0) => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ∀ c p s, Entry c p s → ∃ t, Retires c (trace c) s t ∧
    t.regs.get? .x10 = some 0 ∧ t.mem = (referenceState c.input p s).mem ∧
    links c.input.state (word p t) (reference c.input) ∧
    word p t (address c.input.slot headOffset) = first (reference c.input) ∧
    word p t (address c.input.slot tailOffset) = last (reference c.input) ∧
    word p t (address c.input.slot bytesOffset) = BitVec.ofNat 64 (pending (reference c.input)) ∧
    (reference c.input).Pairwise (fun x y => apart x.block y.block) ∧
    (∀ chunk ∈ reference c.input, chunk.live c.input.extent)
  abi := ∀ c p s, Entry c p s → ∃ t, Retires c (trace c) s t ∧
    t.regs.get? .PC = some c.stop ∧ ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  memorySafety := ∀ c p s, Entry c p s → ∃ t, Retires c (trace c) s t ∧
    (∀ a, ¬ Loan c p a → t.mem[a.toNat]? = s.mem[a.toNat]?) ∧
    ∀ event ∈ trace c, ∀ w a n, event.data = some (w,a,n) → ∀ j : Fin n,
      if w then Loan c p (p.physical (address a j)) else
      (∃ k < 16, address a j = address c.input.query k) ∨
      (∃ k < c.input.extent, address a j = address c.input.state k)
  termination := ∀ c p s, Entry c p s → ∃ t, Retires c (trace c) s t ∧
    (∀ ev u, Retires c ev s u → ev = trace c ∧ u = t) ∧
    t.regs.get? .PC = some c.stop ∧ ∀ event ∈ trace c, event.pc ≠ c.stop
  concurrency := ∀ c p s, Entry c p s → ∀ slots : List (List (Address × BitVec 8)),
    slots.length = (trace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ t, Retires c (trace c) s t ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (referenceState c.input p s).mem ∧
      Interleaves c (PeerSafe c p) s (trace c) (applyPeerWrites t slots.flatten) ∧
      ∀ j < c.input.extent,
        (applyPeerWrites t slots.flatten).mem[(p.physical (address c.input.state j)).toNat]? =
          (referenceState c.input p s).mem[(p.physical (address c.input.state j)).toNat]?
  publicTrace := ∀ c d p q s t, Entry c p s → Entry d q t → c.base = d.base →
    Public c.input d.input → c.stop = d.stop →
      ∃ u v, Retires c (trace c) s u ∧ Retires d (trace d) t v ∧ trace c = trace d
  disclosure := ∀ c p s, Entry c p s → ∃ t, Retires c (trace c) s t ∧
    t.regs.get? .x10 = some 0 ∧ t.mem = (referenceState c.input p s).mem ∧ Kept s t
  timing := sites.all (fun site => timingSafe site.scalar) = true ∧ ∀ c p s, Entry c p s →
    ∃ t, Retires c (trace c) s t ∧ (trace c).length = 16
  effects := ∀ c p s, Entry c p s → ∃ t, Retires c (trace c) s t ∧ Stable p s t ∧
    t.mem = (referenceState c.input p s).mem

end Libp2p.StreamAppend.RISCV64
