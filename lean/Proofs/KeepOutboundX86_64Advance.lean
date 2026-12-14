import Proofs.KeepOutboundX86_64Guards
import Proofs.KeepOutboundX86_64Exit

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

theorem nextIndex (e : Entry c s) (h : Body c s q t) (inside : q.i < c.input.peers.length)
    (pc : t.rip = c.base+101 ∨ t.rip = c.base+254) :
    let atCount := decide (t.rip = c.base+101)
    ∃ u, Steps c [incIndex c (if atCount then 101 else 254),plain c (if atCount then 105 else 258)] t u ∧
      Body c s {q with i := q.i+1} u ∧ u.rip = c.base + (if atCount then 56 else 116) := by
  let m := t.mem.writeSize .q (c.slot 1) (t.mem.readSize .q (c.slot 1) + 1)
  have d : Data c s q.peers m := h.data.push e (by decide) (by decide) (by decide) _
  have step (o p n : Val)
      (here : t.rip = c.base+o)
      (inc : Block c.base (c.base+o) t.regs t.mem
        [(c.base+o,[(false,t.regs.rsp,8),(true,t.regs.rsp,8)])] (c.base+p) t.regs
        (t.mem.writeSize .q t.regs.rsp (t.mem.readSize .q t.regs.rsp+1)))
      (jump : Block c.base (c.base+p) t.regs m [(c.base+p,[])] (c.base+n) t.regs m) :
      ∃ u, Steps c [incIndex c o,plain c p] t u ∧ Body c s {q with i := q.i+1} u ∧
        u.rip = c.base+n := by
    rw [h.sp] at inc
    obtain ⟨u,run,⟨pu,lu,gu,mu⟩,keep⟩ := runBlock (c:=c)
      (inc.thenBlock jump (d.outside.loaded e)) here h.running (h.loaded e)
    change u.mem = m at mu
    refine ⟨u,⟨run,?_,keep⟩,⟨⟨mu.symm ▸ d,lu,by rw [gu,h.sp],h.kept.trans keep⟩,
      by rw [gu,h.array],by rw [gu,h.held],by rw [gu,h.size],by rw [gu];exact h.total,?_,?_⟩,pu⟩
    · intro ev he x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl <;> simp only [incIndex,plain,List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl <;> exact .stack (by decide)
    · change (u.mem.readSize .q (c.slot 1)).toNat = q.i+1
      rw [mu];unfold m
      rw [readSize_writeSize_q,BitVec.toNat_add,h.forward,Nat.mod_eq_of_lt (by have := bounded e;simp;omega)]
      rfl
    · rw [mu];unfold m
      rw [unchanged _ _ (by decide) (by decide) (by decide)];exact h.reverse
  rcases pc with count|rest
  · simp only [count,decide_true,if_true]
    exact step 101 105 56 count (site28 _ _ _) (site29 _ _ _ (canonicalPC e (k:=56) (by decide)))
  · have ne : t.rip ≠ c.base+101 := by rw [rest];bv_omega
    simp only [decide_eq_false ne,Bool.false_eq_true,if_false]
    exact step 254 258 116 rest (site67 _ _ _) (site68 _ _ _ (canonicalPC e (k:=116) (by decide)))

theorem enterSearch (e : Entry c s) (h : Body c s ⟨.count,ps,i,0,k⟩ t) (pc : t.rip = c.base+107) :
    ∃ u, Steps c [slotOp c 107 true 1,slotOp c 111 true 2] t u ∧
      Inv c s ⟨.forward,ps,prefixSize c.input,prefixSize c.input,k⟩ u := by
  have d := h.data.push e (k:=1) (by decide) (by decide) (by decide) t.regs.rbp
  have d' := d.push e (k:=2) (by decide) (by decide) (by decide) t.regs.rbp
  have step := site30 c.base t.regs t.mem
  rw [h.sp] at step
  obtain ⟨u,r,⟨p,l,g,m⟩,a⟩ := runBlock (c:=c)
    (step.thenBlock (site31 _ _ _) (d.outside.loaded e)) pc h.running (h.loaded e)
  rw [h.nextSlot] at r m
  refine ⟨u,⟨r,?_,a⟩,⟨⟨m.symm ▸ d',l,by rw [g,h.sp],h.kept.trans a⟩,
    by rw [g,h.array],by rw [g,h.held],by rw [g,h.size],by rw [g];exact h.total,?_,?_⟩,p⟩
  · intro ev he x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> simp only [slotOp,List.mem_singleton] at hx <;> subst x <;> exact .stack (by decide)
  · rw [m,unchanged _ _ (by decide) (by decide) (by decide),readSize_writeSize_q];exact h.held
  · intro _;rw [m,readSize_writeSize_q];exact h.held

theorem backward (e : Entry c s) (h : Body c s ⟨.reverse,ps,i,j+1,k⟩ t)
    (pc : t.rip = c.base+184) (ix : t.regs.rsi.toNat = j+1) :
    ∃ u, Steps c [plain c 184,slotOp c 187 true 2] t u ∧ Body c s ⟨.reverse,ps,i,j,k⟩ u ∧
      u.rip = c.base+192 ∧ u.regs.rsi.toNat = j := by
  obtain ⟨u,r,⟨p,l,g,m⟩,a⟩ := runBlock (c:=c)
    ((site49 _ _ _).thenBlock (site50 _ _ _) (h.loaded e)) pc h.running (h.loaded e)
  simp only [h.nextSlot] at r m
  have val : (t.regs.rsi-1).toNat = j := by bv_omega
  have d := h.data.push e (k:=2) (by decide) (by decide) (by decide) (t.regs.rsi-1)
  refine ⟨u,⟨r,?_,a⟩,⟨⟨m.symm ▸ d,l,by rw [g];exact h.sp,h.kept.trans a⟩,
    by rw [g];exact h.array,by rw [g];exact h.held,by rw [g];exact h.size,
    by rw [g];exact h.total,?_,?_⟩,p,by rw [g];exact val⟩
  · intro ev he x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl <;> simp only [slotOp,plain,List.mem_singleton,List.not_mem_nil] at hx
    subst x;exact .stack (by decide)
  · rw [m,unchanged _ _ (by decide) (by decide) (by decide)];exact h.forward
  · intro _;rw [m,readSize_writeSize_q];exact val

end Libp2p.KeepOutbound.X86_64
