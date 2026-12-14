import Proofs.PeerFindRISCV64Arguments

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

open Copy.RISCV64 (Peer applyPeers applyPeers_regs)
open ByteComparison.RISCV64 (Within)
set_option maxRecDepth 6000

variable {l : Layout} {initial s : Machine} {sp : Address}

open ByteComparison.RISCV64 (stackRegion linkSlot jobAddress writeRegions callee sequentialTarget)
open Copy.RISCV64 (UserRAM)

def cmpInputs (sp left right : Address) : List Region :=
  [⟨slot sp 14,40⟩,⟨left,48⟩,⟨right,48⟩]

def Fits (outer inner : List Region) : Prop :=
  ∀ r ∈ inner, ∃ q ∈ outer, ∀ a, r.Contains a → q.Contains a

theorem Fits.covers {outer inner : List Region} (fit : Fits outer inner) :
    Covers outer inner := by
  intro r hr a ha
  obtain ⟨q,hq,sub⟩ := fit _ hr
  exact ⟨q,hq,sub a ha⟩

theorem Fits.span {outer inner : List Region} {a : Address} {n : Nat}
    (fit : Fits outer inner) (inside : ∃ r ∈ inner, Span r a n) :
    ∃ q ∈ outer, Span q a n := by
  obtain ⟨r,hr,within⟩ := inside
  obtain ⟨q,hq,sub⟩ := fit _ hr
  exact ⟨q,hq,fun i hi => sub _ (within i hi)⟩

/-- Platform permissions, loaded code and physical separation for a comparison.
The descriptor contents, argument registers and return value are proved separately. -/
structure CompareGrant (l : Layout) (initial : Machine) (sp left right : Address) : Prop where
  fetch : ∀ t, Stable l.p initial t → ByteComparison.RISCV64.Boundary l.p t (compareAt l.base)
    (writeRegions sp (slot sp 20))
  leaf : ∀ t, Stable l.p initial t → ByteEquality.RISCV64.Boundary l.p t (callee (compareAt l.base))
    (cmpInputs sp left right) ⟨slot sp 20,8⟩
  loaded : ByteComparison.RISCV64.ImageMapped (l.p.view initial) (compareAt l.base)
  leafLoaded : ByteEquality.RISCV64.ImageMapped (l.p.view initial) (callee (compareAt l.base))
  codeApart : PrivateInput l (compareAt l.base) ByteComparison.RISCV64.image.length
  leafApart : PrivateInput l (callee (compareAt l.base)) ByteEquality.RISCV64.image.length
  valid : (⟨compareAt l.base,ByteComparison.RISCV64.executableExtent⟩ : Region).Valid
  leafValid : (⟨callee (compareAt l.base),ByteEquality.RISCV64.executableExtent⟩ : Region).Valid
  even : (compareAt l.base).toNat % 2 = 0
  outside : ∀ i, ByteComparison.RISCV64.sitePC (compareAt l.base) i ≠ resume l.base
  outsideLeaf : ∀ i, ByteEquality.RISCV64.sitePC (callee (compareAt l.base)) i ≠ resume l.base
  nestedReturn : ∀ i, ByteEquality.RISCV64.sitePC (callee (compareAt l.base)) i ≠
    sequentialTarget (compareAt l.base) 20
  jobFits : (slot sp 14).toNat + 40 ≤ 2^64
  outputFits : (slot sp 20).toNat + 8 ≤ 2^64
  descriptor : ∀ t, Stable l.p initial t → ByteComparison.RISCV64.DescriptorAccess l.p t (slot sp 14)
  save : ∀ t, Stable l.p initial t → ByteComparison.RISCV64.StackSave l.p (compareAt l.base) sp t
    (writeRegions sp (slot sp 20))
  result : ∀ t, Stable l.p initial t → ByteComparison.RISCV64.MismatchOutput l.p t (slot sp 20)
    (writeRegions sp (slot sp 20))
  stackRead : ∀ t, Stable l.p initial t →
    ReadAt (l.p.view t) t (linkSlot sp) (l.p.physical (linkSlot sp)) 8 (.Load .Data)
  unmasked : ∀ t, Stable l.p initial t →
    (transform_effective_address (.Virtaddr (linkSlot sp)) (.Load .Data)).run t =
      .ok (.Virtaddr (linkSlot sp)) t
  user : ∀ t, Stable l.p initial t → UserRAM t
  privateStack : ∀ a, (stackRegion sp).Contains a → ∀ r ∈ cmpInputs sp left right,
    ∀ b, r.Contains b → l.p.physical a ≠ l.p.physical b
  privateJob : ∀ a, (stackRegion sp).Contains a → ∀ off : BitVec 12,
    off ∈ [0,8,16,24,32,40] → ∀ i < 8,
      l.p.physical a ≠ l.p.physical (jobAddress (slot sp 14) off + BitVec.ofNat 64 i)
  separateStack : ∀ a, (⟨slot sp 20,8⟩ : Region).Contains a → ∀ b,
    (stackRegion sp).Contains b → l.p.physical a ≠ l.p.physical b
  separateOutput : ∀ a, (⟨slot sp 20,8⟩ : Region).Contains a → ∀ r ∈ cmpInputs sp left right,
    ∀ b, r.Contains b → l.p.physical a ≠ l.p.physical b
  reads : Fits l.reads (⟨slot sp 14,48⟩ :: stackRegion sp :: cmpInputs sp left right)
  writes : Fits l.writes (writeRegions sp (slot sp 20))
  saved : ∀ k < 13, ∀ i < 8, ∀ r ∈ writeRegions sp (slot sp 20), ∀ a, r.Contains a →
    l.p.physical a ≠ l.p.physical (slot sp k + BitVec.ofNat 64 i)

variable {left right : Address} {x y : PeerID}

theorem CompareGrant.entry (g : CompareGrant l initial sp left right)
    (stack : Stack l initial sp) (code : Code l initial)
    (a : Identifier l initial left x) (b : Identifier l initial right y)
    (frame : Frame l.p l.writes initial s) (ready : Prepared l sp left right x y s) :
    ByteComparison.RISCV64.Entry l.p (compareAt l.base) (slot sp 14) left right (slot sp 20)
      sp (resume l.base) (cmpInputs sp left right) s := by
  have st := frame.stable
  have lift {t : Machine} (h : ByteComparison.RISCV64.Stable l.p s t) :
      Stable l.p initial t := st.trans (Stable.compare h)
  have job : ByteEquality.RISCV64.readJob l.p s (slot sp 14) = (Libp2p.PeerFind.RISCV64.descriptor x y).leaf :=
    congrArg ByteComparison.RISCV64.Descriptor.leaf ready.data.decoded
  have pc : s.regs.get? .PC = some (ByteComparison.RISCV64.sitePC (compareAt l.base) 0) := by
    change s.regs.get? .PC = some (compareAt l.base + 0#64)
    rw [BitVec.add_zero,ready.pc]
  refine ⟨g.fetch s st,?_,?_,g.valid,g.even,pc,g.outside,g.outsideLeaf,
    VarintLength.RISCV64.aligned_offset _ code.even 104 (by decide),
    ready.stack,ready.link,ready.descriptor,ready.lhs,ready.rhs,ready.out,
    g.descriptor s st,g.save s st,g.result s st,fun t h => g.stackRead t (lift h),
    fun t h => g.unmasked t (lift h),fun t h => g.user t (lift h),g.privateStack,
    g.privateJob,g.separateStack⟩
  · refine ⟨fun t h => g.leaf t (lift h),g.leafValid,?_,?_,by simp [cmpInputs],?_,?_,
      g.jobFits,?_,?_,g.outputFits,(stack.read 14 (by decide)).aligned,a.aligned,b.aligned,
      (stack.write 20 (by decide)).aligned,g.separateOutput,g.nestedReturn⟩
    · intro i hi
      exact (frame.view_outside _ (g.leafApart i hi)).trans (g.leafLoaded i hi)
    · intro r hr v hv i hi
      obtain ⟨q,hq,hv'⟩ := g.writes.covers r hr v hv
      exact g.leafApart i hi q hq v hv'
    · rw [job]
      exact List.mem_cons_of_mem _ (List.mem_cons_self)
    · rw [job]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))
    · rw [job]
      exact a.valid
    · rw [job]
      exact b.valid
  · intro i hi
    exact (frame.view_outside _ (g.codeApart i hi)).trans (g.loaded i hi)

#print axioms CompareGrant.entry

end Libp2p.PeerFind.RISCV64
