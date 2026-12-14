import Proofs.PeerFindRISCV64Grant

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

open ByteComparison.RISCV64 (writeRegions protectedRegions stackRegion publicTrace readJob)
variable {left right : Address} {x y : PeerID}

theorem CompareGrant.protect (g : CompareGrant l initial sp left right) :
    Covers l.protectedData
      (protectedRegions (slot sp 14) sp (slot sp 20) (cmpInputs sp left right)) := by
  intro r hr a ha
  have inRead : r ∈ (⟨slot sp 14,48⟩ :: stackRegion sp :: cmpInputs sp left right) ∨
      r ∈ writeRegions sp (slot sp 20) := by
    simp only [protectedRegions,writeRegions,List.mem_append,List.mem_cons,List.not_mem_nil] at hr ⊢
    rcases hr with (job | rest) | input
    · exact Or.inl (Or.inl job)
    · exact Or.inr rest
    · exact Or.inl (Or.inr (Or.inr input))
  rcases inRead with rd | wr
  · obtain ⟨q,hq,inside⟩ := g.reads.covers _ rd a ha
    exact ⟨q,List.mem_append_left _ hq,inside⟩
  · obtain ⟨q,hq,inside⟩ := g.writes.covers _ wr a ha
    exact ⟨q,List.mem_append_right _ hq,inside⟩

theorem CompareGrant.confined {events : List Event} (g : CompareGrant l initial sp left right)
    (within : ByteComparison.RISCV64.ObservationsWithin (compareAt l.base) (slot sp 14) sp
      (slot sp 20) (cmpInputs sp left right) events) : Confined l events := by
  intro e he
  obtain ⟨pc,operands⟩ := within e he
  refine ⟨Or.inr pc,?_⟩
  intro a ha
  have h := operands a ha
  unfold Within at h ⊢
  cases w : a.write <;> simp only [w,Bool.false_eq_true,ite_false,ite_true] at h ⊢
  · exact g.reads.span h
  · exact g.writes.span h

theorem CompareGrant.keep {t : Machine} (g : CompareGrant l initial sp left right)
    (frame : ByteComparison.RISCV64.Frame l.p (writeRegions sp (slot sp 20)) s t)
    (ptr : G.x2.get s = some sp) (restored : G.x2.get t = some sp) :
    LoopKept l sp s t := by
  refine ⟨?_,?_⟩
  · intro r ne retained
    by_cases eq : r = .x2
    · subst r
      exact restored.trans ptr.symm
    have other : ByteComparison.RISCV64.localRegister r.reg = false := by
      cases r <;> first | rfl | contradiction
    have h := frame.stable.registers _ other
    cases r <;> exact h
  · intro k hk
    exact ByteComparison.RISCV64.mapped_equal 8 fun i hi => frame.view_outside _ (g.saved k hk i hi)

def resultWord (x y : PeerID) : Address := if equalID x y then 1 else 0

theorem comparatorWord {t : Machine} (stack : Stack l initial sp)
    (a : Identifier l initial left x) (b : Identifier l initial right y)
    (frame : Frame l.p l.writes initial s) (ready : Prepared l sp left right x y s)
    (result : ByteComparison.RISCV64.Result l.p (compareAt l.base) (slot sp 14)
      left right (slot sp 20) sp (resume l.base) s t) :
    wordAt l t (slot sp 20) = resultWord x y := by
  have mem := result.2
  rw [compare_reference a b frame ready.data] at mem
  let scratch := ByteComparison.RISCV64.saveLinkState l.p (compareAt l.base) sp (resume l.base) s
  let after := VarintPut.RISCV64.patchWord scratch (l.p.physical (slot sp 20)) (resultWord x y)
  have view : l.p.view t = l.p.view after := by
    have h : t.mem = after.mem := mem
    unfold Placement.view
    rw [h]
  unfold wordAt
  rw [view]
  exact ByteComparison.RISCV64.mapped_saved_word _ scratch _ _ (stack.write 20 (by decide)).contiguous

def callTrace (base sp left right : Address) (x y : PeerID) : List Event :=
  publicTrace (compareAt base) (slot sp 14) left right (slot sp 20) sp (descriptor x y)

theorem compareRun (g : CompareGrant l initial sp left right) (stack : Stack l initial sp)
    (code : Code l initial) (a : Identifier l initial left x) (b : Identifier l initial right y)
    (frame : Frame l.p l.writes initial s) (ready : Prepared l sp left right x y s) :
    ∃ t, Segment l s t 465 (callTrace l.base sp left right x y) ∧ At l initial 41 t ∧ LoopKept l sp s t ∧
      wordAt l t (slot sp 20) = resultWord x y := by
  obtain ⟨t,run,abi,cmp,result,_,safe⟩ :=
    ByteComparison.RISCV64.certifiedInvocation (g.entry stack code a b frame ready)
  have widened : Frame l.p l.writes s t := by
    apply (Frame.compare cmp).widen
    rintro addr ⟨r,hr,v,hv,eq⟩
    obtain ⟨q,hq,inside⟩ := g.writes.covers r hr v hv
    exact ⟨q,hq,v,inside,eq⟩
  refine ⟨t,?_,⟨code,frame.trans widened,abi.1⟩,g.keep cmp ready.stack abi.2.2.1,
    comparatorWord stack a b frame ready result⟩
  unfold callTrace
  rw [← ready.data.decoded]
  refine ⟨?_,g.confined safe,?_⟩
  · simpa only [List.append_nil] using Path.comparator g.protect run (.done t)
  · have bound := ByteComparison.RISCV64.traceLength (compareAt l.base) (slot sp 14) left right
      (slot sp 20) sp (readJob l.p s (slot sp 14))
    rw [ready.data.decoded] at bound ⊢
    have len : (descriptor x y).leaf.count.toNat = x.length := idLength_nat x
    have fits := x.lengthFits
    unfold idExtent at fits
    rw [len] at bound
    exact Nat.le_trans bound (by omega)

#print axioms compareRun

end Libp2p.PeerFind.RISCV64
