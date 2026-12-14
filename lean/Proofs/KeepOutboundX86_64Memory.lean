import Proofs.KeepOutboundX86_64Ranges

namespace Libp2p.KeepOutbound.X86_64
open X86
open Reference.KeepOutbound
open ListOutbound.X86_64 (Span)
open VarintLength.X86_64 (ambient)
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
variable {c : Context} {s t u : Cpu} {m n : Mem} {a b : Val} {ps : List Peer} {q : Cursor} {i j k : Nat}
open VarintLength.X86_64 (writeN_outside may_readN)
open MplexHeader.X86_64.Memory (Agree)

theorem Outside.code (h : Outside c s.mem m) (e : Entry c s) (code : CodeByte c a) :
    m.read a = s.mem.read a :=
  h a (fun st => e.stackApart _ (stackSpan st) code)
    (fun l => (e.arrayApart _ (inArray e l)).2 code)

theorem Outside.loaded (h : Outside c s.mem m) (e : Entry c s) : ImageLoaded c.base m := by
  refine Eq.trans ?_ e.code
  apply List.map_congr_left
  intro i hi
  rw [h.code e (.inl ⟨i,List.mem_range.mp hi,rfl⟩)]

theorem Outside.leaf (h : Outside c s.mem m) (e : Entry c s) :
    ListOutbound.X86_64.ImageLoaded (outboundBase c.base) m := by
  refine Eq.trans ?_ e.lookup
  apply List.map_congr_left
  intro i hi
  rw [h.code e (.inr ⟨i,List.mem_range.mp hi,rfl⟩)]

theorem Outside.node (h : Outside c s.mem m) (e : Entry c s)
    (inside : ∀ a, Span b 8 a → NodeByte c a) :
    m.readSize .q b = s.mem.readSize .q b := by
  apply Agree.readWord
  intro a ha
  have sep := e.nodeApart a (inside a ha)
  exact h a (fun st => sep.1 (stackSpan st)) (fun bad => sep.2 (inArray e bad))

theorem Outside.limit (h : Outside c s.mem m) (e : Entry c s) (hk : k < 3) :
    m.readSize .q (c.limits + BitVec.ofNat 64 (8*k)) =
    s.mem.readSize .q (c.limits + BitVec.ofNat 64 (8*k)) := by
  apply Agree.readWord
  rintro a ⟨j,hj,rfl⟩
  have sep := e.limitsApart (c.limits + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 j)
    ⟨8*k+j,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]⟩
  exact h _ (fun st => sep.1 (stackSpan st)) (fun bad => sep.2 (inArray e bad))

theorem Outside.returnWord (h : Outside c s.mem m) (e : Entry c s) :
    m.readSize .q (c.slot 14) = c.stop := by
  rw [← e.returnWord]
  apply Agree.readWord
  intro a ha
  have st := stackByte (by decide : 14 < 15) ha
  apply h
  · rintro ⟨j,hj,eq⟩
    obtain ⟨i,hi,rfl⟩ := ha
    rw [Context.slot,BitVec.add_assoc,← BitVec.ofNat_add] at eq
    have same := congrArg BitVec.toNat ((BitVec.add_right_inj c.stack).mp eq)
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
    omega
  · exact fun l => (e.arrayApart _ (inArray e l)).1 st

theorem Outside.push (h : Outside c n m) (hk : k < 14) (v : Val) :
    Outside c n (m.writeSize .q (c.slot k) v) := by
  intro a st l
  exact (writeN_outside _ _ _ _ 8 (fun i hi eq => st (localByte hk ⟨i,hi,eq⟩))).trans (h a st l)

theorem Outside.set (h : Outside c n m) (hk : k < c.input.peers.length) (v : Peer) :
    Outside c n (m.writeSize .d (c.cell k) (v.setWidth 64)) := by
  intro a st l
  exact (writeN_outside _ _ _ _ 4 (fun i hi eq => l (listByte hk ⟨i,hi,eq⟩))).trans (h a st l)

theorem unchanged (m : Mem) (v : Val) (hi : i < 15) (hj : j < 15) (ne : i ≠ j) :
    (m.writeSize .q (c.slot j) v).readSize .q (c.slot i) = m.readSize .q (c.slot i) := by
  apply Agree.readWord
  exact fun _ ha => writeN_outside _ _ _ _ 8 (fun l hl eq => slotSeparate hi hj ne ha ⟨l,hl,eq⟩)

theorem unchangedCell (e : Entry c s) (m : Mem) (v : Peer) (hi : i < 15) (hj : j < c.input.peers.length) :
    (m.writeSize .d (c.cell j) (v.setWidth 64)).readSize .q (c.slot i) = m.readSize .q (c.slot i) := by
  apply Agree.readWord
  exact fun _ ha => writeN_outside _ _ _ _ 4 (fun l hl eq =>
    (e.arrayApart _ (inArray e (listByte hj ⟨l,hl,eq⟩))).1 (stackByte hi ha))

theorem Contents.push (h : Contents c m ps) (e : Entry c s)
    (hk : k < 14) (v : Val) (len : ps.length = c.input.peers.length) :
    Contents c (m.writeSize .q (c.slot k) v) ps := by
  intro i w cell
  have hi : i < c.input.peers.length := len ▸ (List.getElem?_eq_some_iff.mp cell).choose
  rw [← h i w cell]
  apply may_readN _ 4
  exact fun j hj => writeN_outside _ _ _ _ 8 (fun l hl eq =>
    (e.arrayApart _ (inArray e (listByte hi ⟨j,hj,rfl⟩))).1 (stackByte (by omega : k < 15) ⟨l,hl,eq⟩))

theorem Contents.set (h : Contents c m ps) (e : Entry c s) (hk : k < c.input.peers.length)
    (v : Peer) (len : ps.length = c.input.peers.length) :
    Contents c (m.writeSize .d (c.cell k) (v.setWidth 64)) (ps.set k v) := by
  intro i w hi
  rw [List.getElem?_set] at hi
  by_cases eq : k = i
  · subst i
    have lt : k < ps.length := len.symm ▸ hk
    simp [lt] at hi
    rw [readPeer,hi]
  · simp [eq] at hi
    have ilt : i < c.input.peers.length := len ▸ (List.getElem?_eq_some_iff.mp hi).choose
    rw [← h i w hi]
    apply may_readN _ 4
    exact fun j hj => writeN_outside _ _ _ _ 4 (fun l hl =>
      cellApart e ilt hk (Ne.symm eq) ⟨j,hj⟩ ⟨l,hl⟩)

end Libp2p.KeepOutbound.X86_64
