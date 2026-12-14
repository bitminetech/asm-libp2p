import Proofs.PeerFindRISCV64Job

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


theorem compareEntry_get (base : Address) (r : G) (h : r ≠ .x1) :
    r.get (compareEntry base s) = r.get s := by
  unfold compareEntry
  rw [G.putPC]
  change r.get (G.x1.set _ _) = _
  rw [G.after,if_neg h,G.putNext,prepare,G.putNext]

theorem enterCall (h : At l initial callIndex s)
    (even : Sail.BitVec.access (compareAt l.base) 0 = 0#1) :
    Segment l s (compareEntry l.base s) 1 [plain l.base callIndex] := by
  refine h.scalar rfl (compareEntry l.base) ?_ ?_
  · intro t ps
    simp only [compareEntry,prepare,Copy.RISCV64.put_peers]
  · intro t _ stable code
    exact branch_to_comparator code even (h.code.boundary.profile _ (stable.stage _ _)).compressed

structure Prepared (l : Layout) (sp left right : Address) (x y : PeerID) (t : Machine) : Prop where
  pc : t.regs.get? .PC = some (compareAt l.base)
  link : G.x1.get t = some (resume l.base)
  stack : G.x2.get t = some sp
  descriptor : G.x10.get t = some (slot sp 14)
  lhs : G.x11.get t = some left
  rhs : G.x12.get t = some right
  out : G.x13.get t = some (slot sp 20)
  data : JobReady l t sp x y

def argumentTrace (base : Address) : List Event :=
  [plain base 37, plain base 38, plain base 39, plain base callIndex]

theorem passArguments {left right : Address} {x y : PeerID}
    (start : At l initial 37 s) (ptr : G.x2.get s = some sp)
    (a : G.x10.get s = some left) (b : G.x12.get s = some right)
    (h : JobReady l s sp x y) (even : Sail.BitVec.access (compareAt l.base) 0 = 0#1) :
    ∃ t, Segment l s t 4 (argumentTrace l.base) ∧ Frame l.p l.writes initial t ∧ Prepared l sp left right x y t ∧
      (∀ r : G, r ≠ .x1 → Working r = false → r.get t = r.get s) ∧
      l.p.view t = l.p.view s := by
  obtain ⟨p37,h38⟩ := start.move .x11 .x10 a rfl (sequential_eq _ 37 38 rfl)
  obtain ⟨p38,h39⟩ := h38.addi .x10 .x2 112 (x := sp) (by rw [regStep_get]; exact ptr)
    rfl (sequential_eq _ 38 39 rfl)
  obtain ⟨p39,h40⟩ := h39.addi .x13 .x2 160 (x := sp)
    (by simp only [regStep_get]; exact ptr) rfl (sequential_eq _ 39 40 rfl)
  have p40 := enterCall h40 even
  refine ⟨_,((p37.append p38).append p39).append p40,h40.frame.call l.base,
    ⟨read_put _ _ _,?_,?_,?_,?_,?_,?_,h⟩,?_,rfl⟩
  · rw [compareEntry,G.putPC]
    exact read_put _ _ _
  · rw [compareEntry_get _ _ (by decide)]
    simp only [regStep_get]
    exact ptr
  · rw [compareEntry_get _ _ (by decide)]
    simp only [regStep_get]
    rfl
  · rw [compareEntry_get _ _ (by decide)]
    simp only [regStep_get]
    rfl
  · rw [compareEntry_get _ _ (by decide)]
    simp only [regStep_get]
    exact b
  · rw [compareEntry_get _ _ (by decide)]
    simp only [regStep_get]
    rfl
  · intro r ne hr
    rw [compareEntry_get _ r ne]
    simp only [regStep_get]
    cases r <;> first | rfl | contradiction

structure LoopKept (l : Layout) (sp : Address) (s t : Machine) : Prop where
  regs : ∀ r : G, r ≠ .x1 → Working r = false → r.get t = r.get s
  spills : ∀ k < 13, wordAt l t (slot sp k) = wordAt l s (slot sp k)

theorem prepareComparison {cursor query : Address} {x y : PeerID}
    (start : At l initial 24 s) (stack : Stack l initial sp)
    (ptr : G.x2.get s = some sp) (record : G.x19.get s = some cursor)
    (q : G.x9.get s = some query) (ql : G.x18.get s = some (idLength y))
    (leftLen : Field l initial (cursor + 16) 8 (idLength x))
    (even : Sail.BitVec.access (compareAt l.base) 0 = 0#1) :
    ∃ t, Segment l s t 17 ((pairTrace l.base cursor ++ jobTrace l.base sp) ++ argumentTrace l.base) ∧ Frame l.p l.writes initial t ∧
      Prepared l sp (cursor + 24) query x y t ∧ LoopKept l sp s t := by
  obtain ⟨u,pair,at29,keep,a,ll,b,rr,cap⟩ := loadPair (sp := sp) start record q ql leftLen
  obtain ⟨v,job,at37,keep',a',b',data⟩ :=
    writeJob at29 stack ((keep.regs .x2 rfl).trans ptr) a ll b rr cap
  have preserved := keep.trans keep'
  obtain ⟨t,args,frame,prepared,regs,mem⟩ :=
    passArguments at37 ((preserved.regs .x2 rfl).trans ptr) a' b' data even
  refine ⟨t,(pair.append job).append args,frame,prepared,
    fun r ne hr => (regs r ne hr).trans (preserved.regs r hr),?_⟩
  intro k hk
  rw [wordAt,mem]
  exact preserved.spills k hk

#print axioms prepareComparison

end Libp2p.PeerFind.RISCV64
