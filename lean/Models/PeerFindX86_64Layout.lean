import Models.PeerFindX86_64Schedule

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open Discv5.Baseline (Region)
open MplexHeader (Disjoint)

def innerCode (base : Val) := ByteComparison.X86_64.callee (compareAt base)
def innerReturn (base : Val) := ByteComparison.X86_64.sitePC (compareAt base) 21
def innerStack (sp : Val) := sp - 8 - 16
def jobPtr (sp : Val) := sp + 32
def resultPtr (sp : Val) := sp + 80

/-- Load addresses, branch destinations and the three linked executable regions. -/
structure Loaded (base : Val) (m : Mem) : Prop where
  wrapper : HasImage base m
  comparison : ByteComparison.X86_64.ImageLoaded (compareAt base) m
  leaf : ByteEquality.X86_64.ImageLoaded (innerCode base) m

structure CodeAddresses (base : Val) : Prop where
  compare : canonical (compareAt base) = true
  sites : ∀ i, canonical (ByteComparison.X86_64.sitePC (compareAt base) i) = true
  inner : canonical (innerCode base) = true
  innerSites : ∀ i, canonical (ByteEquality.X86_64.sitePC (innerCode base) i) = true
  resumePC : canonical (resume base) = true
  external : ∀ i, resume base ≠ ByteComparison.X86_64.sitePC (compareAt base) i
  externalLeaf : ∀ i, resume base ≠ ByteEquality.X86_64.sitePC (innerCode base) i
  innerExternal : ∀ i, innerReturn base ≠ ByteEquality.X86_64.sitePC (innerCode base) i

structure TextApart (base p : Val) (len : Nat) : Prop where
  wrapper : Disjoint base image.length p len
  comparison : Disjoint (compareAt base) ByteComparison.x86Bytes.length p len
  leaf : Disjoint (innerCode base) ByteEquality.X86_64.image.length p len

/-- The call area consists of the two return slots, the six-word job, and one result word.
This contract describes addresses and accessible extents only. -/
structure StackLayout (base sp : Val) : Prop where
  stackAlign : (innerStack sp).toNat % 16 = 8
  descriptorAlign : (jobPtr sp).toNat % 8 = 0
  outputAlign : (resultPtr sp).toNat % 8 = 0
  descriptorFit : Region.Valid ⟨jobPtr sp, 48⟩
  callerFit : Region.Valid ⟨sp - 8, 8⟩
  slotFit : Region.Valid ⟨innerStack sp, 8⟩
  outFit : Region.Valid ⟨resultPtr sp, 8⟩
  outJob : Region.Disjoint ⟨resultPtr sp, 8⟩ ⟨jobPtr sp, 40⟩
  slotJob : Disjoint (jobPtr sp) 48 (innerStack sp) 8
  slotCaller : Disjoint (sp - 8) 8 (innerStack sp) 8
  jobCaller : Disjoint (jobPtr sp) 48 (sp - 8) 8
  outReturn : Disjoint (sp - 8) 8 (resultPtr sp) 8
  leafReturn : ByteEquality.X86_64.ReturnApart (innerStack sp) (resultPtr sp)
  code : TextApart base (innerStack sp) 128

structure IDLayout (sp p : Val) : Prop where
  align : p.toNat % 8 = 0
  fit : Region.Valid ⟨p, 48⟩
  apart : Disjoint p 48 (innerStack sp) 128
  output : Region.Disjoint ⟨resultPtr sp, 8⟩ ⟨p, 48⟩

end Libp2p.PeerFind.X86_64
