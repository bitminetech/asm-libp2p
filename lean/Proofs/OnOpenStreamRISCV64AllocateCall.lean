import Proofs.HeapAllocRISCV64Equal
import Proofs.OnOpenStreamRISCV64Stages
noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

open SeenFind (AtByte)


variable {m h : Machine}

theorem apartWord (e : Boundary c p s) (m : Machine) (i j : Nat)
    (hi : i+8 ≤ 128) (hj : j+8 ≤ 128) (al : j%8 = 0) (dis : i+8 ≤ j ∨ j+8 ≤ i) (v : Word) :
    loadWord p (storeWord p m (c.frame+word j) v) (c.frame+word i) = loadWord p m (c.frame+word i) := by
  apply preserved e (stackWrite j al hj) (fun _ a => .inl (framePart e hi a))
  rintro _ ⟨⟨k,hk⟩,rfl⟩ ⟨⟨l,hl⟩,eq⟩
  unfold word at eq; bv_omega

theorem preparedRest (e : Boundary c p s) (f : Searched c p s h) :
    Delta p c.rest (spills c p s) (allocMem c p h) :=
  packet e (packet e (packet e (connectedRest e f) 40 (by decide) (by decide) (by decide) 4)
    64 (by decide) (by decide) (by decide) (word c.q.count))
    80 (by decide) (by decide) (by decide) (word (bytes c.q))

theorem allocationValue (e : Boundary c p s) (ok : online c.q) (h : Machine) :
    loadWord p (allocate c p h) (c.frame+56) = allocation c.q := by
  apply allocationRead (e.valid.heap ok) (allocMem c p h) c.state (c.frame+56) (storeWord p) (loadWord p)
  · exact fun m v => latest e m (stackWrite 56 (by decide) (by decide)) v
  intro m i slot v
  apply preserved e (.inr (.inr ⟨i,slot,rfl⟩))
    (fun _ h => .inl (framePart e (i:=56) (by decide) h))
  exact fun _ g f => e.disjoint _ (statePart e slot.2 f) (framePart e (i:=56) (by decide) g)

theorem heapArea (e : Boundary c p s) {x : Address} (w : c.allocate.owned x) :
    AtByte (c.frame+56) 8 x ∨ c.stateMem.Contains x := by
  obtain ⟨a,h,j,hj,rfl⟩ := w
  rcases h with rfl|⟨i,hi,rfl⟩
  · exact .inl ⟨⟨j,hj⟩,rfl⟩
  · exact .inr (statePart e (i:=i) hi.2 ⟨⟨j,hj⟩,rfl⟩)

theorem heapSub (e : Boundary c p s) (x : Address) (w : c.allocate.owned x) : c.rest x := by
  rcases heapArea e w with a|a
  · exact .inl (tailPart (i:=56) (by decide) (by decide) a)
  · exact .inr (.inl a)

theorem heapKeep (e : Boundary c p s) (d : Delta p c.allocate.owned (allocMem c p h) (allocate c p h))
    (i : Nat) (hi : i+8 ≤ 128) (dis : i+8 ≤ 56 ∨ 64 ≤ i) :
    loadWord p (allocate c p h) (c.frame+word i) = loadWord p (allocMem c p h) (c.frame+word i) := by
  apply Delta.read e d (fun _ g => restOwned e _ (heapSub e _ g))
    (fun _ a => .inl (framePart e hi a))
  intro x a b
  rcases heapArea e b with g|g
  · obtain ⟨⟨j,hj⟩,rfl⟩ := a
    obtain ⟨⟨k,hk⟩,eq⟩ := g
    unfold word at eq; bv_omega
  · exact e.disjoint _ g (framePart e hi a)

theorem allocateCall (e : Boundary c p s) (ok : online c.q) (f : Searched c p s h)
    (st : Stable p s t) (args : allocateArgs c p h t) :
    ∃ u, Piece c p t u .allocate ∧ Live c p s u 36 ∧ u.mem = (allocate c p h).mem ∧
      u.regs.get? .x2 = some c.frame ∧
      Delta p c.allocate.owned (allocMem c p h) (allocate c p h) ∧
      Delta p c.rest (spills c p s) (allocate c p h) := by
  have en := e.allocateEntry ok h t f st args
  obtain ⟨u,run,⟨frame,pc,_,result⟩,foot⟩ := HeapAlloc.RISCV64.verified en
  have stable : Stable p t u := ⟨fun r hr => frame.registers r (by cases r <;> first | rfl | contradiction),
    frame.tags,frame.effects,frame.cycles,frame.choices,frame.ordinary⟩
  have eq : u.mem = (allocate c p h).mem :=
    result.trans (HeapAlloc.RISCV64.sameWrites p c.state (c.frame+56) args.2.2 (HeapAlloc.reference c.q.heap))
  have d : Delta p c.allocate.owned (allocMem c p h) (allocate c p h) := by
    intro a ha
    rw [← eq,foot a ha,args.2.2]
  have change := (preparedRest e f).chain d (heapSub e)
  exact ⟨u,⟨en,run⟩,nextLive e (st.trans stable) (change.same eq) pc,eq,
    (frame.registers .x2 rfl).trans args.1.2.2.1,d,change⟩

end Libp2p.OnOpenStream.RISCV64
