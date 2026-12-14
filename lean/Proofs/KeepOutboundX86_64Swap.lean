import Proofs.KeepOutboundX86_64Advance
import Proofs.KeepOutboundX86_64Contract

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

theorem swapData (e : Entry c s) (h : Working c s q m)
    (hi : i < c.input.peers.length) (hj : j < c.input.peers.length)
    {x y : Peer} (xi : q.peers[i]? = some x) (yj : q.peers[j]? = some y) :
    Working c s {q with peers := exchange q.peers (j,i)}
      ((m.writeSize .d (c.cell j) (x.setWidth 64)).writeSize .d (c.cell i) (y.setWidth 64)) := by
  have len := h.perm.length_eq
  refine ⟨⟨⟨(h.outside.set hj x).set hi y,?_,(exchange_perm _ _).trans h.perm⟩,?_,?_,?_⟩,?_,?_⟩
  · simp only [exchange,yj,xi]
    exact (h.contents.set e hj x len).set e hi y (by simp [len])
  · intro l lo lt
    rw [unchangedCell e _ _ (by omega) hi,unchangedCell e _ _ (by omega) hj]
    exact h.savedRegs l lo lt
  · rw [unchangedCell e _ _ (by decide) hi,unchangedCell e _ _ (by decide) hj,h.node]
  · rw [unchangedCell e _ _ (by decide) hi,unchangedCell e _ _ (by decide) hj,h.quota]
  · rw [unchangedCell e _ _ (by decide) hi,unchangedCell e _ _ (by decide) hj];exact h.forward
  · rw [unchangedCell e _ _ (by decide) hi,unchangedCell e _ _ (by decide) hj];exact h.reverse

def swapTrace (c : Context) (i j : Nat) :=
  [slotOp c 230 false 1,slotOp c 234 false 2,element c 239 false i,element c 242 false j,
    element c 245 true j,element c 248 true i,plain c 251]

theorem swapSafe (hi : i < c.input.peers.length) (hj : j < c.input.peers.length) : Safe c (swapTrace c i j) := by
  intro ev he x hx
  simp only [swapTrace,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [slotOp,element,plain,List.mem_singleton,List.not_mem_nil] at hx
  all_goals first | contradiction | subst x;first | exact .stack (by decide) | exact .list hi | exact .list hj

theorem cellAt (v : Val) (ix : v.toNat = i) : c.array + v*4 = c.cell i := by
  rw [Context.cell,← ix,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.mul_comm,BitVec.setWidth_eq]
  rfl

theorem swap (e : Entry c s) (h : Body c s ⟨.reverse,ps,i,j,k⟩ t)
    (pc : t.rip = c.base+230) (hi : i < c.input.peers.length)
    (hj : j < c.input.peers.length) (room : k < prefixSize c.input) :
    ∃ u, Steps c (swapTrace c i j) t u ∧ Body c s ⟨.forward,exchange ps (j,i),i,j,k+1⟩ u ∧
      u.rip = c.base+254 := by
  have len : ps.length = c.input.peers.length := h.data.perm.length_eq
  let x := ps[i]'(by omega)
  let y := ps[j]'(by omega)
  have xi : ps[i]? = some x := List.getElem?_eq_getElem (by omega)
  have yj : ps[j]? = some y := List.getElem?_eq_getElem (by omega)
  have r1 := h.data.contents i x xi
  have r2 := h.data.contents j y yj
  have left : c.array + t.mem.readSize .q (c.slot 1)*4 = c.cell i := cellAt _ h.forward
  have right : c.array + t.mem.readSize .q (c.slot 2)*4 = c.cell j :=
    cellAt _ (h.reverse (by intro bad;cases bad))
  have code := h.loaded e
  have first := ((((site60 c.base t.regs t.mem).thenBlock (site61 _ _ _) code).thenBlock
    (site62 _ _ _) code).thenBlock (site63 _ _ _) code).thenBlock (site64 _ _ _) code
  simp only [h.sp,h.array,show c.slot 1 + 8 = c.slot 2 from slot_next c 1,
    left,right,r1,r2,fitMask] at first
  have d := swapData e h.work hi hj xi yj
  have second := first.thenBlock (site65 _ _ _) ((h.data.outside.set hj x).loaded e)
  simp only [left,fitMask] at second
  have both := second.thenBlock (site66 _ _ _) (d.outside.loaded e)
  obtain ⟨u,run,⟨p,l,g,m⟩,a⟩ := runBlock (c:=c) both pc h.running code
  have w : Working c s ⟨.reverse,exchange ps (j,i),i,j,k⟩ u.mem := by rw [m];exact d
  refine ⟨u,⟨run,swapSafe hi hj,a⟩,⟨⟨w.toData,l,by rw [g],h.kept.trans a⟩,
    by rw [g],by rw [g];exact h.held,by rw [g];exact h.size,?_,w.forward,
    fun _ => w.reverse (by intro bad;cases bad)⟩,p⟩
  rw [g]
  change (t.regs.r13 + 1).toNat = k+1
  have eq : t.regs.r13.toNat = k := h.total
  have := bounded e
  have : k < c.input.peers.length := Nat.lt_of_lt_of_le room (Nat.min_le_right _ _)
  rw [BitVec.toNat_add,eq,Nat.mod_eq_of_lt (by simp;omega)]
  rfl

end Libp2p.KeepOutbound.X86_64
