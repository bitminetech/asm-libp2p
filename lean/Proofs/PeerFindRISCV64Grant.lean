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
