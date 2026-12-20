import Models.PeerScoreRISCV64Entry

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def Call.indexCall (c : Call) : PeerIdx.RISCV64.Call :=
  ⟨c.peerIndex,c.a.state,c.frame+128,c.frame+136,c.base+112,c.a.extent⟩

def Call.parametersCall (c : Call) (i : Nat) : Params.RISCV64.Call :=
  ⟨c.params,c.a.state,c.frame+144,c.frame+152,c.base+156,c.a.extent,word (TopicAt.slotOffset c.a.table i)⟩

def Call.pairCall (c : Call) : PeerTopicAt.RISCV64.Call :=
  ⟨c.cell,c.a.state,c.frame+144,c.frame+160,c.base+208,c.a.extent⟩

structure Text (c : Call) (p : Mapping) (s : Machine) (base stop : Word)
    (length : Nat) (bytes : List (BitVec 8)) : Prop where
  valid : (⟨base,length⟩ : Region).Valid
  even : base.toNat % 2 = 0
  executable : p.executable stop
  returnEven : Sail.BitVec.access stop 0 = 0#1
  span : bytes.length ≤ length
  image : ∀ i < bytes.length, (p.view s).byteAt (base + word i) = bytes[i]!
  ordinary : ∀ i < length, p.ordinary (base + word i)
  apart : ∀ i < length, ¬c.owned (base + word i)
  link : ∀ i < 2, ¬c.owned (stop + word i)
  outside : ∀ i < length, base + word i ≠ c.caller
  fetch : ∀ t, Stable p s t → ∀ a n, (n = 2 ∨ n = 4) → Span ⟨base,length⟩ a n →
    ReadAt (p.view t) t a (p.physical a) n (.InstructionFetch ())

structure Linked (c : Call) (p : Mapping) (s : Machine) : Prop where
  readable : ∀ i < c.a.extent, p.readable (c.a.state + word i)
  index : Text c p s c.peerIndex (c.base+112) PeerIdx.RISCV64.executableExtent PeerIdx.RISCV64.image
  indexOutside : ∀ site ∈ PeerIdx.RISCV64.sites, c.peerIndex + word site.offset ≠ c.base+112
  parameters : Text c p s c.params (c.base+156) Params.RISCV64.executableExtent Params.RISCV64.image
  parametersOutside : ∀ site ∈ Params.RISCV64.sites, c.params + word site.offset ≠ c.base+156
  pair : Text c p s c.cell (c.base+208) PeerTopicAt.RISCV64.executableExtent PeerTopicAt.RISCV64.image
  pairOutside : ∀ site ∈ PeerTopicAt.RISCV64.sites, c.cell + word site.offset ≠ c.base+208
  ip : Text c p s c.count (c.base+520) IpCount.RISCV64.executableExtent IpCount.RISCV64.image
  ipOutside : ∀ site ∈ IpCount.RISCV64.sites, c.count + word site.offset ≠ c.base+520

def indexObservation (o : PeerIdx.RISCV64.Observation) : Observation :=
  ⟨o.pc,o.granules,o.data⟩

def parametersObservation (o : Params.RISCV64.Observation) : Observation :=
  ⟨o.pc,o.granules,o.data⟩

def pairObservation (o : PeerTopicAt.RISCV64.Observation) : Observation :=
  ⟨o.pc,o.granules,o.data⟩

def ipObservation (o : IpCount.RISCV64.Observation) : Observation :=
  ⟨o.pc,o.granules,o.data⟩

/-- The four leaves contain no floating-point instructions. Each call carries the
    complete integer-machine run from the linked entry to its first return. -/
inductive Path (c : Call) : Machine → Binary64.File → List Observation → Machine → Binary64.File → Prop
  | localSteps {s t f g es} (run : Segment c.base c.caller s f es t g) : Path c s f es t g
  | append {s t u f g h xs ys} (left : Path c s f xs t g) (right : Path c t g ys u h) :
      Path c s f (xs ++ ys) u h
  | index {s t f es}
      (run : PeerIdx.RISCV64.FirstReturn c.peerIndex (c.base+112) s es t) :
      Path c s f (es.map indexObservation) t f
  | parameters {s t f es}
      (run : Params.RISCV64.FirstReturn c.params (c.base+156) s es t) :
      Path c s f (es.map parametersObservation) t f
  | pair {s t f es}
      (run : PeerTopicAt.RISCV64.FirstReturn c.cell (c.base+208) s es t) :
      Path c s f (es.map pairObservation) t f
  | ip {s t f es}
      (run : IpCount.RISCV64.FirstReturn c.count (c.base+520) s es t) :
      Path c s f (es.map ipObservation) t f

end Libp2p.PeerScore.RISCV64
