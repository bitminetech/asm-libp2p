import Proofs.KeepOutboundX86_64Temp
import Proofs.KeepOutboundX86_64Prologue
import Proofs.KeepOutboundX86_64Compare
import Proofs.KeepOutboundX86_64Test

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

theorem Body.branch (h : Body c s q t) (live : u.ms = none) (mem : u.mem = t.mem)
    (keep : Kept t u) (regs : u.regs = t.regs) : Body c s q u := by
  apply h.same live mem keep <;> rw [regs]

theorem Body.nextSlot (h : Body c s q t) : t.regs.rsp+8 = c.slot 2 := by
  rw [h.sp];exact slot_next c 1

theorem guard17 (e : Entry c s) (h : Body c s q t) (pc : t.rip = c.base + 56) :
    ∃ u, Steps c [slotOp c 56 false 1,plain c 60,plain c 63] t u ∧ Body c s q u ∧
      u.regs.rsi.toNat = q.i ∧ u.rip = (if prefixSize c.input ≤ q.i then c.base+107 else c.base+65) := by
  obtain ⟨a,ra,⟨pa,la,ga,ma⟩,ka⟩ := runBlock (c:=c) (site17 _ _ _) pc h.running (h.loaded e)
  obtain ⟨u,ru,⟨pu,lu,gu,mu⟩,ku⟩ := runBlock (c:=c)
    (site18 _ _ _ (canonicalPC e (k:=107) (by decide))) pa la (ma.symm ▸ h.loaded e)
  rw [h.sp] at ra ga
  rw [ga] at gu pu
  have kept := ka.trans ku
  refine ⟨u,⟨ra.append ru,?_,kept⟩,h.same lu (mu.trans ma) kept ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · intro ev he x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp only [slotOp,plain,List.mem_singleton,List.not_mem_nil] at hx
    subst x;exact .stack (by decide)
  all_goals try solve | rw [gu] | rw [gu];exact h.sp.symm
  · rw [gu];exact h.forward
  · simp only at pu
    rw [h.held,h.forward] at pu;exact pu

theorem guard34 (e : Entry c s) (h : Body c s q t) (pc : t.rip = c.base + 127) :
    ∃ u, Steps c [slotOp c 127 false 1,plain c 131,plain c 134] t u ∧ Body c s q u ∧
      u.regs.rsi.toNat = q.i ∧ u.rip = (if c.input.peers.length ≤ q.i then c.base+263 else c.base+136) := by
  obtain ⟨a,ra,⟨pa,la,ga,ma⟩,ka⟩ := runBlock (c:=c) (site34 _ _ _) pc h.running (h.loaded e)
  obtain ⟨u,ru,⟨pu,lu,gu,mu⟩,ku⟩ := runBlock (c:=c)
    (site35 _ _ _ (canonicalPC e (k:=263) (by decide))) pa la (ma.symm ▸ h.loaded e)
  rw [h.sp] at ra ga
  rw [ga] at gu pu
  have kept := ka.trans ku
  refine ⟨u,⟨ra.append ru,?_,kept⟩,h.same lu (mu.trans ma) kept ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · intro ev he x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp only [slotOp,plain,List.mem_singleton,List.not_mem_nil] at hx
    subst x;exact .stack (by decide)
  all_goals try solve | rw [gu] | rw [gu];exact h.sp.symm
  · rw [gu];exact h.forward
  · simp only at pu
    rw [h.size,h.forward] at pu;exact pu

theorem guard46 (e : Entry c s) (h : Body c s q t) (pc : t.rip = c.base + 174)
    (phase : q.phase ≠ .count) :
    ∃ u, Steps c [slotOp c 174 false 2,plain c 179,plain c 182] t u ∧ Body c s q u ∧
      u.regs.rsi.toNat = q.j ∧ u.rip = (if q.j = 0 then c.base+263 else c.base+184) := by
  obtain ⟨a,ra,⟨pa,la,ga,ma⟩,ka⟩ := runBlock (c:=c) (site46 _ _ _) pc h.running (h.loaded e)
  obtain ⟨u,ru,⟨pu,lu,gu,mu⟩,ku⟩ := runBlock (c:=c)
    (site47 _ _ _ (canonicalPC e (k:=263) (by decide))) pa la (ma.symm ▸ h.loaded e)
  rw [h.nextSlot] at ra ga
  rw [ga] at gu pu
  have kept := ka.trans ku
  refine ⟨u,⟨ra.append ru,?_,kept⟩,h.same lu (mu.trans ma) kept ?_ ?_ ?_ ?_ ?_,?_,?_⟩
  · intro ev he x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> simp only [slotOp,plain,List.mem_singleton,List.not_mem_nil] at hx
    subst x;exact .stack (by decide)
  all_goals try solve | rw [gu] | rw [gu];exact h.sp.symm
  · rw [gu];exact h.reverse phase
  · simp only at pu
    have eq : t.mem.readSize .q (c.slot 2) = 0 ↔ q.j = 0 := by
      rw [← h.reverse phase];bv_omega
    simpa only [eq] using pu


theorem guard32 (e : Entry c s) (h : Body c s q t) (pc : t.rip = c.base + 116) :
    ∃ u, Steps c [slotOp c 116 false 3,plain c 121] t u ∧ Body c s q u ∧
      u.rip = (if c.input.quota ≤ q.total then c.base+263 else c.base+127) := by
  obtain ⟨u,r,⟨p,l,g,m⟩,a⟩ := runBlock (c:=c)
    (site32 _ _ _ (canonicalPC e (k:=263) (by decide))) pc h.running (h.loaded e)
  have addr : t.regs.rsp + 16 = c.slot 3 := by rw [h.sp];exact slotPlus c 1 2
  rw [addr] at r p
  rw [h.data.quota,h.total] at p
  refine ⟨u,⟨r,?_,a⟩,h.branch l m a g,p⟩
  intro ev he x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl <;> simp only [slotOp,plain,List.mem_singleton,List.not_mem_nil] at hx
  subst x;exact .stack (by decide)
theorem guard44 (e : Entry c s) (h : Body c s q t) (pc : t.rip = c.base + 169)
    {bit : Bool} (val : t.regs.rax = ListOutbound.outcome bit) :
    ∃ u, Steps c [plain c 169,plain c 172] t u ∧ Body c s q u ∧
      u.rip = (if bit then c.base+174 else c.base+254) := by
  obtain ⟨u,r,⟨p,l,g,m⟩,a⟩ := runBlock (c:=c)
    (site44 _ _ _ (canonicalPC e (k:=254) (by decide))) pc h.running (h.loaded e)
  rw [val] at p
  refine ⟨u,⟨r,?_,a⟩,h.branch l m a g,by cases bit <;> exact p⟩
  intro ev he x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl <;> simp [plain] at hx

theorem guard58 (e : Entry c s) (h : Body c s q t) (pc : t.rip = c.base + 225)
    {bit : Bool} (val : t.regs.rax = ListOutbound.outcome bit) :
    ∃ u, Steps c [plain c 225,plain c 228] t u ∧ Body c s q u ∧
      u.rip = (if bit then c.base+174 else c.base+230) := by
  obtain ⟨u,r,⟨p,l,g,m⟩,a⟩ := runBlock (c:=c)
    (site58 _ _ _ (canonicalPC e (k:=174) (by decide))) pc h.running (h.loaded e)
  rw [val] at p
  refine ⟨u,⟨r,?_,a⟩,h.branch l m a g,by cases bit <;> exact p⟩
  intro ev he x hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl <;> simp [plain] at hx


end Libp2p.KeepOutbound.X86_64
