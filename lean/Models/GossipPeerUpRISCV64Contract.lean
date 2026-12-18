import Requirements.DwRingRISCV64Equal
import Requirements.ZeroRISCV64Equal
import Requirements.StreamOpenRISCV64Equal
import Requirements.StreamIndexRISCV64Equal
import Models.GossipPeerUpRISCV64
import Requirements.GossipPeerUp
noncomputable section
namespace Libp2p.GossipPeerUp.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

abbrev address (a : Address) (n : Nat) := a + word n

abbrev Mapping := Discv5.RISCV64.LinuxRAM.Placement

structure Call where
  base : Address
  state : Address
  request : Address
  stack : Address
  caller : Address
  q : Request

def volatile : Register → Bool
  | .PC | .x1 | .x2 | .nextPC | .x5 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Stable (p : Discv5.RISCV64.LinuxRAM.Placement) (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
  ordinary : RAMFrame p.ordinary s t



def Call.text (c : Call) : Region := ⟨c.base,executableExtent⟩
def Call.frame (c : Call) := c.stack-112
def Call.localMem (c : Call) : Region := ⟨c.frame,112⟩
def Call.stateMem (c : Call) : Region := ⟨c.state,c.q.extent⟩
def Call.requestMem (c : Call) : Region := ⟨c.request,8⟩
def Call.nested (c : Call) : Region := ⟨c.frame-1280,1280⟩
def Call.protected (c : Call) (a : Address) :=
  c.text.Contains a ∨ c.requestMem.Contains a ∨ ∃ i < 2, a = address c.caller i
def Call.localWord (c : Call) (a : Address) :=
  ∃ i, i % 8 = 0 ∧ i+8 ≤ 112 ∧ a = c.frame+word i
def Call.writable (c : Call) (a : Address) :=
  c.localWord a ∨ ∃ i, (i % 8 = 0 ∧ i+8 ≤ c.q.extent) ∧ a = c.state+word i
def Call.edits (c : Call) (a : Address) :=
  c.stateMem.Contains a ∨ c.nested.Contains a
def Call.owned (c : Call) (a : Address) := c.localMem.Contains a ∨ c.edits a
def Call.tail (c : Call) (x : Address) := ∃ i, 48 ≤ i ∧ i < 112 ∧ x = address c.frame i
def Call.rest (c : Call) (x : Address) := c.tail x ∨ c.edits x
def Call.readable (c : Call) (a : Address) (n : Nat) :=
  n = 8 ∧ (c.writable a ∨ a = c.request)
def Call.allowed (c : Call) (a : Address) (n : Nat) :=
  c.readable a n ∨ (n = 8 ∧ c.writable a)
def loadWord (p : Mapping) (s : Machine) (a : Word) : Word := mappedBytes (p.view s) a 8
def storeWord (p : Mapping) (s : Machine) (a v : Word) := patchWord s (p.physical a) v


def Call.lookup (c : Call) : DwRing.RISCV64.Call :=
  ⟨c.base-2880,c.state,c.request,c.frame+48,c.base+64,c.q.extent⟩
def Call.wipe (c : Call) := c.base-42016
def Call.jobPtr (c : Call) := c.frame+56
def Call.dst (c : Call) := c.state+ring c.q
def Call.attempt (c : Call) : StreamOpen.RISCV64.Call :=
  ⟨c.base+38720,c.state,c.frame+48,c.frame+88,c.frame,c.base+204,c.q.stream⟩
def Call.resolve (c : Call) : StreamIndex.RISCV64.Call :=
  ⟨c.base-18352,c.state,c.frame+88,c.frame+96,c.base+228,c.q.extent⟩

def spills (c : Call) (p : Mapping) (s : Machine) :=
  let m := storeWord p s (c.frame+8) c.caller
  let m := storeWord p m (c.frame+16) c.state
  let m := storeWord p m (c.frame+24) c.request
  storeWord p m (c.frame+32) (peer c.q)

def lookupMem (c : Call) (p : Mapping) (s : Machine) :=
  reset (storeWord p) c.state c.q (spills c p s)

def located (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (lookupMem c p s) (c.frame+48) (ring c.q)

def descriptor (c : Call) (p : Mapping) (m : Machine) :=
  let m := storeWord p m (c.frame+56) (word (bytes c.q))
  let m := storeWord p m (c.frame+64) 0
  storeWord p m (c.frame+72) (word (bytes c.q))

def wipeMem (c : Call) (p : Mapping) (s : Machine) := descriptor c p (located c p s)
def cleared (c : Call) (p : Mapping) (s : Machine) :=
  Zero.RISCV64.storeMany p true (bytes c.q/8) c.dst (wipeMem c p s)

def pack (c : Call) (p : Mapping) (q : StreamOpen.Request) (m : Machine) :=
  let m := storeWord p m (c.frame+48) (StreamOpen.conn q)
  let m := storeWord p m (c.frame+56) q.target
  let m := storeWord p m (c.frame+64) q.tag
  let m := storeWord p m (c.frame+72) q.list
  storeWord p m (c.frame+80) q.count

def attemptMem (c : Call) (p : Mapping) (s : Machine) := pack c p c.q.stream (cleared c p s)
def resolveMem (c : Call) (p : Mapping) (s : Machine) :=
  StreamOpen.RISCV64.result c.attempt p (attemptMem c p s)
def resolved (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (resolveMem c p s) (c.frame+96) (indexOf c.q)

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (storeWord p)
    (fun m a n => Zero.RISCV64.storeMany p true (n/8) a
      (descriptor c p (storeWord p m (c.frame+48) (ring c.q))))
    (fun m stream =>
      let m := StreamOpen.RISCV64.result c.attempt p (pack c p stream m)
      if opened c.q = 0 then m else storeWord p m (c.frame+96) (indexOf c.q))
    c.state c.q (spills c p s)

def Args (c : Call) (t : Machine) (pc lr first key : Word) :=
  t.regs.get? .PC = some pc ∧ t.regs.get? .x1 = some lr ∧ t.regs.get? .x2 = some c.frame ∧
  t.regs.get? .x10 = some first ∧ t.regs.get? .x11 = some key

def lookupArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.lookup.base (c.base+64) c.state c.request ∧
  t.regs.get? .x12 = some (c.frame+48) ∧ t.mem = (lookupMem c p s).mem

def wipeArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.wipe (c.base+112) c.jobPtr c.dst ∧ t.mem = (wipeMem c p s).mem

def attemptArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.attempt.base (c.base+204) c.state (c.frame+48) ∧
  t.regs.get? .x12 = some (c.frame+88) ∧ t.mem = (attemptMem c p s).mem

def resolveArgs (c : Call) (p : Mapping) (s t : Machine) :=
  Args c t c.resolve.base (c.base+228) c.state (c.frame+88) ∧
  t.regs.get? .x12 = some (c.frame+96) ∧ t.mem = (resolveMem c p s).mem

def WipeEntry (c : Call) (p : Mapping) (t : Machine) :=
  Zero.RISCV64.Entry p c.wipe c.jobPtr c.dst (c.base+112) [⟨c.jobPtr,24⟩] t

structure Boundary (c : Call) (p : Mapping) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some c.base
  statePtr : s.regs.get? .x10 = some c.state
  requestPtr : s.regs.get? .x11 = some c.request
  stackPtr : s.regs.get? .x2 = some c.stack
  returnPtr : s.regs.get? .x1 = some c.caller
  valid : Valid c.q
  textValid : c.text.Valid
  frameValid : c.localMem.Valid
  space : 1392 ≤ c.stack.toNat
  stateValid : c.stateMem.Valid
  requestValid : c.requestMem.Valid
  image : ImageMapped (p.view s) c.base
  disjoint : ∀ a, c.stateMem.Contains a → ¬c.localMem.Contains a
  even : c.base.toNat % 2 = 0
  returnEven : Sail.BitVec.access c.caller 0 = 0#1
  returnOutside : ∀ site ∈ sites, c.base + BitVec.ofNat 64 site.offset ≠ c.caller
  stateAligned : c.state.toNat % 8 = 0
  requestAligned : c.request.toNat % 8 = 0
  stackAligned : c.stack.toNat % 16 = 0
  resumeExecutable : p.executable c.caller
  profile : ∀ t, Stable p s t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) →
    Span c.text a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())
  read : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    ReadAt (p.view t) t a (p.physical a) n (.Load .Data)
  readUnmasked : ∀ t, Stable p s t → ∀ a n, c.readable a n →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p s t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  write : ∀ t, Stable p s t → ∀ a, c.writable a →
    VarintLength.RISCV64.OrdinaryWordWrite t a (p.physical a)
  contiguous : ∀ a, c.writable a → ∀ i < 8,
    p.physical (address a i) = address (p.physical a) i
  ordinary : ∀ a, c.owned a → p.ordinary (p.physical a)
  injective : ∀ a b, c.owned a → c.owned b → p.physical a = p.physical b → a = b
  dataApart : ∀ a, c.localMem.Contains a → ∀ b, c.stateMem.Contains b → p.physical b ≠ p.physical a
  apart : ∀ a, c.owned a → ∀ b, c.protected b → p.physical b ≠ p.physical a


  reserved : ∀ a, c.localMem.Contains a → ¬c.edits a
  aligned : ∀ a, c.allowed a 8 → a.toNat % 8 = 0
  lookupEven : (c.base-2880).toNat % 2 = 0
  wipeEven : (c.base-42016).toNat % 2 = 0
  attemptEven : (c.base+38720).toNat % 2 = 0
  resolveEven : (c.base-18352).toNat % 2 = 0
  multiply : ∀ t, Stable p s t → (currentlyEnabled .Ext_M).run t = .ok true t ∧
    ∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t
  inputs : Inputs (loadWord p s) c.state c.request c.q
  nestedValid : c.nested.Valid
  resetInputs : Inputs (loadWord p (lookupMem c p s)) c.state c.request c.q
  clearedInputs : Inputs (loadWord p (cleared c p s)) c.state c.request c.q
  streamTable : opened c.q ≠ 0 → loadWord p (resolveMem c p s) (c.state+1312) =
    word c.q.stream.table.streams.offset
  ringInside : ∀ a, (⟨c.dst,bytes c.q⟩ : Region).Contains a → c.stateMem.Contains a
  lookupEntry : ∀ t, Stable p s t → lookupArgs c p s t → DwRing.RISCV64.Entry c.lookup p t
  wipeEntry : ∀ t, Stable p s t → wipeArgs c p s t → WipeEntry c p t
  attemptEntry : ∀ t, Stable p s t → attemptArgs c p s t → StreamOpen.RISCV64.Boundary c.attempt p t
  attemptSpace : ∀ a, c.attempt.owned a → c.rest a
  resolveEntry : opened c.q ≠ 0 → ∀ t, Stable p s t → resolveArgs c p s t →
    StreamIndex.RISCV64.Entry c.resolve p t

def event (base : Address) (i : Fin 66) (data : Option (Address × Nat) := none) : Observation :=
  let pc := sitePC base i
  ⟨pc, granulesAt pc (siteAt i).encoding, data⟩

inductive Segment (base stop : BitVec 64) : Machine → List Observation → Machine → Prop
  | done (state : Machine) : Segment base stop state [] state
  | next {before after final : Machine} {tail : List Observation} (site : Site)
      (beforeReturn : before.regs.get? .PC ≠ some stop)
      (inImage : site ∈ sites) (atPC : before.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (fetched : (LeanRV64D.Functions.fetch ()).run before = .ok (Encoding.fetchResult site.encoding) before)
      (decoded : site.encoding.decode.run before = .ok site.instr before)
      (retired : (retireDecoded site.encoding.width site.instr).run before = .ok true after)
      (rest : Segment base stop after tail final) :
      Segment base stop before (observe base site before :: tail) final

def savePath (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some (c.frame+8,8)),
   event c.base 2 (some (c.frame+16,8)),
   event c.base 3 (some (c.frame+24,8)),
   event c.base 4 (some (c.request,8)),
   event c.base 5,
   event c.base 6,
   event c.base 7 (some (c.state+1328,8)),
   event c.base 8,
   event c.base 9 (some (c.frame+32,8)),
   event c.base 10,
   event c.base 11,
   event c.base 12 (some (c.state+peer c.q+168,8)),
   event c.base 13 (some (c.state+peer c.q+176,8)),
   event c.base 14,
   event c.base 15]
def preparePath (c : Call) : List Observation :=
  [event c.base 16 (some (c.frame+16,8)),
   event c.base 17 (some (c.state+1176,8)),
   event c.base 18,
   event c.base 19,
   event c.base 20 (some (c.frame+56,8)),
   event c.base 21,
   event c.base 22 (some (c.frame+64,8)),
   event c.base 23 (some (c.frame+72,8)),
   event c.base 24 (some (c.frame+48,8)),
   event c.base 25,
   event c.base 26,
   event c.base 27]
def planPath (c : Call) : List Observation :=
  [event c.base 28 (some (c.frame+16,8)),
   event c.base 29 (some (c.frame+32,8)),
   event c.base 30,
   event c.base 31 (some (c.state+peer c.q+8,8)),
   event c.base 32,
   event c.base 33,
   event c.base 34 (some (c.state+1296,8)),
   event c.base 35,
   event c.base 36 (some (c.frame+48,8))]
def submitPath (c : Call) : List Observation :=
  [event c.base 37,
   event c.base 38 (some (c.frame+56,8)),
   event c.base 39,
   event c.base 40 (some (c.frame+64,8)),
   event c.base 41 (some (c.frame+72,8)),
   event c.base 42 (some (c.state+1160,8)),
   event c.base 43 (some (c.state+1208,8)),
   event c.base 44,
   event c.base 45,
   event c.base 46,
   event c.base 47 (some (c.frame+80,8)),
   event c.base 48,
   event c.base 49,
   event c.base 50]
def inspectPath (c : Call) : List Observation :=
  [event c.base 51 (some (c.frame+88,8)),
   event c.base 52]
def resolvePath (c : Call) : List Observation :=
  [event c.base 53 (some (c.frame+16,8)),
   event c.base 54,
   event c.base 55,
   event c.base 56]
def publishPath (c : Call) : List Observation :=
  [event c.base 57 (some (c.frame+16,8)),
   event c.base 58 (some (c.frame+32,8)),
   event c.base 59,
   event c.base 60 (some (c.frame+96,8)),
   event c.base 61 (some (c.state+peer c.q+80,8))]
def finishPath (c : Call) : List Observation :=
  [event c.base 62,
   event c.base 63 (some (c.frame+8,8)),
   event c.base 64,
   event c.base 65]

inductive Block where
  | code (path : List Observation)
  | lookup | wipe | attempt | resolve

def Piece (c : Call) (p : Mapping) (u v : Machine) : Block → Prop
  | .code path => Segment c.base c.caller u path v
  | .lookup => DwRing.RISCV64.Entry c.lookup p u ∧ DwRing.RISCV64.Run c.lookup u v
  | .wipe => WipeEntry c p u ∧ Zero.RISCV64.readJob p u c.jobPtr =
      ⟨word (bytes c.q),0,word (bytes c.q)⟩ ∧
      Zero.RISCV64.Serial c.wipe c.jobPtr c.dst (c.base+112) p u v
  | .attempt => StreamOpen.RISCV64.Boundary c.attempt p u ∧ StreamOpen.RISCV64.Run c.attempt p u v
  | .resolve => StreamIndex.RISCV64.Entry c.resolve p u ∧ StreamIndex.RISCV64.Run c.resolve u v

def Chain (c : Call) (p : Mapping) (u v : Machine) : List Block → Prop
  | [] => u = v
  | k::ks => ∃ w, Piece c p u w k ∧ Chain c p w v ks

def route (c : Call) : List Block :=
  [.code (savePath c),.lookup,.code (preparePath c),.wipe,.code (planPath c),
    .code (submitPath c),.attempt,.code (inspectPath c)] ++
  (if opened c.q = 0 then [] else [.code (resolvePath c),.resolve,.code (publishPath c)]) ++
  [.code (finishPath c)]

def Run (c : Call) (p : Mapping) (s t : Machine) := Chain c p s t (route c)

end Libp2p.GossipPeerUp.RISCV64
