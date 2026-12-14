import Proofs.PeerFindRISCV64Compare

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


structure Record (l : Layout) (initial : Machine) (sp cursor query : Address) (e : Entry) : Prop where
  tag : Field l initial (cursor + 4) 4 e.occupancy
  occupied : e.occupancy ≠ 0#32 →
    Field l initial (cursor + 16) 8 (idLength e.id) ∧
    Identifier l initial (cursor + 24) e.id ∧ CompareGrant l initial sp (cursor + 24) query

def Records (l : Layout) (initial : Machine) (sp cursor query : Address) : List Entry → Prop
  | [] => True
  | e :: es => Record l initial sp cursor query e ∧ Records l initial sp (cursor + 184) query es

structure Live (l : Layout) (initial : Machine) (sp node query out cursor count : Address)
    (id : PeerID) (s : Machine) : Prop where
  ptr : G.x2.get s = some sp
  root : G.x22.get s = some node
  q : G.x9.get s = some query
  ql : G.x18.get s = some (idLength id)
  output : G.x21.get s = some out
  record : G.x19.get s = some cursor
  remaining : G.x20.get s = some count
  saved : Saved l initial sp s 13

variable {node query out cursor count : Address} {id : PeerID} {t : Machine}

theorem Live.keep (h : Live l initial sp node query out cursor count id s)
    (keep : LoopKept l sp s t) : Live l initial sp node query out cursor count id t :=
  ⟨(keep.regs .x2 (by decide) rfl).trans h.ptr,(keep.regs .x22 (by decide) rfl).trans h.root,
    (keep.regs .x9 (by decide) rfl).trans h.q,(keep.regs .x18 (by decide) rfl).trans h.ql,
    (keep.regs .x21 (by decide) rfl).trans h.output,(keep.regs .x19 (by decide) rfl).trans h.record,
    (keep.regs .x20 (by decide) rfl).trans h.remaining,
    fun k hk => (h.saved k hk).trans (congrArg some (keep.spills k hk).symm)⟩

theorem Live.same (h : Live l initial sp node query out cursor count id s)
    (mem : l.p.view t = l.p.view s)
    (regs : ∀ r : G, Working r = false → r.get t = r.get s) :
    Live l initial sp node query out cursor count id t := by
  refine h.keep ⟨fun r _ => regs r,?_⟩
  intro k _
  rw [wordAt,mem]
  rfl

theorem Live.next (h : Live l initial sp node query out cursor count id s)
    (pc : At l initial 45 s) :
    ∃ u, Segment l s u 3 [plain l.base 45, plain l.base 46, plain l.base 47] ∧ At l initial 21 u ∧
      Live l initial sp node query out (cursor + 184) (count - 1) id u := by
  obtain ⟨u,seg,next,ptr,rem,mem,keep⟩ := advance pc h.record h.remaining
  refine ⟨u,seg,next,(keep .x2 (by decide) (by decide)).trans h.ptr,
    (keep .x22 (by decide) (by decide)).trans h.root,(keep .x9 (by decide) (by decide)).trans h.q,
    (keep .x18 (by decide) (by decide)).trans h.ql,(keep .x21 (by decide) (by decide)).trans h.output,
    ptr,rem,?_⟩
  intro k hk
  rw [wordAt,mem]
  exact h.saved k hk

theorem inspectTag {e : Entry} (start : At l initial 21 s)
    (h : Live l initial sp node query out cursor count id s)
    (nonzero : count ≠ 0) (row : Record l initial sp cursor query e) :
    ∃ u, Segment l s u 2 [plain l.base 21, reading l.base 22 (cursor + 4) 4] ∧ At l initial 23 u ∧ Live l initial sp node query out cursor count id u ∧
      G.x5.get u = some (e.occupancy.setWidth 64) := by
  obtain ⟨a,p22⟩ := start.skip .x20 74 48 h.remaining nonzero rfl
    (target_eq _ 21 48 74#13 rfl) (sequential_eq _ 21 22 rfl)
  obtain ⟨b,p23⟩ := p22.lwu ((fall_get _).trans h.record) rfl row.tag.grant
    (row.tag.kept p22.frame) (sequential_eq _ 22 23 rfl)
  refine ⟨_,a.append b,p23,h.same rfl ?_,?_⟩
  · intro r fixed
    rw [regStep_get,if_neg (by intro eq; subst r; contradiction),fall_get]
  · rw [regStep_get,if_pos rfl]

def inspectTrace (base sp cursor query : Address) (x y : PeerID) : List Event :=
  (([plain base 23] ++ ((pairTrace base cursor ++ jobTrace base sp) ++ argumentTrace base)) ++
    callTrace base sp (cursor + 24) query x y) ++ [reading base 41 (slot sp 20)]

theorem inspectID {e : Entry} (start : At l initial 23 s)
    (h : Live l initial sp node query out cursor count id s) (stack : Stack l initial sp)
    (input : Identifier l initial query id) (row : Record l initial sp cursor query e)
    (tag : G.x5.get s = some (e.occupancy.setWidth 64)) (occupied : e.occupancy ≠ 0#32) :
    ∃ u, Segment l s u 484 (inspectTrace l.base sp cursor query e.id id) ∧ At l initial 42 u ∧ Live l initial sp node query out cursor count id u ∧
      G.x10.get u = some (resultWord e.id id) := by
  have nonzero : e.occupancy.setWidth 64 ≠ 0 := by
    intro eq
    apply occupied
    simpa using congrArg (BitVec.setWidth 32) eq
  obtain ⟨a,p24⟩ := start.skip .x5 58 45 tag nonzero rfl
    (target_eq _ 23 45 58#13 rfl) (sequential_eq _ 23 24 rfl)
  have live := h.same (t := fall l.base 23 s) rfl (fun r _ => fall_get r)
  obtain ⟨len,identifier,g⟩ := row.occupied occupied
  have even : Sail.BitVec.access (compareAt l.base) 0 = 0#1 :=
    (by have align := VarintLength.RISCV64.aligned_offset _ g.even 0 (by decide)
        simpa using align)
  obtain ⟨u,b,frame,ready,keep⟩ :=
    prepareComparison p24 stack live.ptr live.record live.q live.ql len even
  obtain ⟨v,c,p41,keep',value⟩ := compareRun g stack start.code identifier input frame ready
  have at41 := (live.keep keep).keep keep'
  obtain ⟨d,p42⟩ := p41.ld .x10 .x2 160 at41.ptr (show sp + (160#12).signExtend 64 = slot sp 20 from rfl)
    rfl (stack.read 20 (by decide)) value (sequential_eq _ 41 42 rfl)
  refine ⟨_,((a.append b).append c).append d,p42,at41.same rfl ?_,?_⟩
  · intro r fixed
    rw [regStep_get,if_neg (by intro eq; subst r; contradiction)]
  · rw [regStep_get,if_pos rfl]

#print axioms inspectTag
#print axioms inspectID

end Libp2p.PeerFind.RISCV64
