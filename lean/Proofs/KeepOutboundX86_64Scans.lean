import Proofs.KeepOutboundX86_64Advance
import Proofs.KeepOutboundX86_64Invoke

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

def countTrace (c : Context) (i : Nat) :=
  [slotOp c 56 false 1,plain c 60,plain c 63] ++ invokeTrace c 0 c.input.peers i ++
    [plain c 98,incIndex c 101,plain c 105]

theorem counted (e : Entry c s) (h : Body c s ⟨.count,c.input.peers,i,0,k⟩ t)
    (pc : t.rip = c.base+56) (inside : i < prefixSize c.input) (le : k ≤ i)
    {bit : Bool} (known : Classified c.input.outbound c.input.peers i bit) :
    ∃ u, Steps c (countTrace c i) t u ∧ Inv c s ⟨.count,c.input.peers,i+1,0,k+bit.toNat⟩ u := by
  obtain ⟨a,ra,ha,ia,pa⟩ := guard17 e h pc
  simp only [if_neg (Nat.not_le_of_gt inside)] at pa
  obtain ⟨b,rb,hb,pb,val⟩ := invoke e ha 0 pa ia known
  obtain ⟨v,rv,⟨pv,lv,gv,mv⟩,kv⟩ :=
    runBlock (c:=c) (site27 _ _ _) pb hb.running (hb.loaded e)
  have r : Steps c [plain c 98] b v := by
    refine ⟨rv,?_,kv⟩
    intro ev he
    obtain rfl := List.mem_singleton.mp he
    simp [plain]
  have hi : i < c.input.peers.length := Nat.lt_of_lt_of_le inside (Nat.min_le_right _ _)
  have hv : Body c s ⟨.count,c.input.peers,i,0,k+bit.toNat⟩ v := by
    refine ⟨⟨mv.symm ▸ hb.data,lv,by rw [gv];exact hb.sp,hb.kept.trans kv⟩,
      by rw [gv];exact hb.array,by rw [gv];exact hb.held,by rw [gv];exact hb.size,?_,
      by rw [mv];exact hb.forward,fun h => (h rfl).elim⟩
    rw [gv]
    change (b.regs.r13 + b.regs.rax).toNat = k+bit.toNat
    have cnt : b.regs.r13.toNat = k := hb.total
    rw [val,BitVec.toNat_add,cnt]
    have := bounded e
    cases bit <;> simp [ListOutbound.outcome] <;> omega
  have after := nextIndex e hv hi (.inl pv)
  simp only [pv,decide_true,if_true] at after
  obtain ⟨u,ru,hu,pu⟩ := after
  exact ⟨u,((ra.join rb).join r).join ru,hu,pu⟩

def rightTrace (c : Context) (ps : List Peer) (i : Nat) :=
  [slotOp c 116 false 3,plain c 121,slotOp c 127 false 1,plain c 131,plain c 134] ++
    invokeTrace c 1 ps i ++ [plain c 169,plain c 172]

theorem scanRight (e : Entry c s) (h : Body c s ⟨.forward,ps,i,j,k⟩ t)
    (pc : t.rip = c.base+116) (need : k < c.input.quota) (inside : i < c.input.peers.length)
    {bit : Bool} (known : Classified c.input.outbound ps i bit) :
    ∃ u, Steps c (rightTrace c ps i) t u ∧ Body c s ⟨.forward,ps,i,j,k⟩ u ∧
      u.rip = (if bit then c.base+174 else c.base+254) := by
  obtain ⟨a,ra,ha,pa⟩ := guard32 e h pc
  simp only [if_neg (Nat.not_le_of_gt need)] at pa
  obtain ⟨b,rb,hb,ib,pb⟩ := guard34 e ha pa
  simp only [if_neg (Nat.not_le_of_gt inside)] at pb
  obtain ⟨d,rd,hd,pd,val⟩ := invoke e hb 1 pb ib known
  obtain ⟨u,ru,hu,pu⟩ := guard44 e hd pd val
  exact ⟨u,((ra.join rb).join rd).join ru,hu,pu⟩

def leftTrace (c : Context) (ps : List Peer) (j : Nat) :=
  [slotOp c 174 false 2,plain c 179,plain c 182,plain c 184,slotOp c 187 true 2] ++
    invokeTrace c 2 ps j ++ [plain c 225,plain c 228]

theorem scanLeft (e : Entry c s) (h : Body c s ⟨.reverse,ps,i,j+1,k⟩ t)
    (pc : t.rip = c.base+174) {bit : Bool} (known : Classified c.input.outbound ps j bit) :
    ∃ u, Steps c (leftTrace c ps j) t u ∧ Body c s ⟨.reverse,ps,i,j,k⟩ u ∧
      u.rip = (if bit then c.base+174 else c.base+230) := by
  obtain ⟨a,ra,ha,ia,pa⟩ := guard46 e h pc (by intro bad;cases bad)
  simp only [if_neg (Nat.succ_ne_zero j)] at pa
  obtain ⟨b,rb,hb,pb,ib⟩ := backward e ha pa ia
  obtain ⟨d,rd,hd,pd,val⟩ := invoke e hb 2 pb ib known
  obtain ⟨u,ru,hu,pu⟩ := guard58 e hd pd val
  exact ⟨u,((ra.join rb).join rd).join ru,hu,pu⟩

theorem skipToHead (h : Body c s ⟨.forward,ps,i,j,k⟩ t) (e : Entry c s)
    (inside : i < c.input.peers.length) (pc : t.rip = c.base+254) :
    ∃ u, Steps c [incIndex c 254,plain c 258] t u ∧ Inv c s ⟨.forward,ps,i+1,j,k⟩ u := by
  have after := nextIndex e h inside (.inr pc)
  have ne : t.rip ≠ c.base+101 := by rw [pc];bv_omega
  simp only [decide_eq_false ne,Bool.false_eq_true,if_false] at after
  exact after

end Libp2p.KeepOutbound.X86_64
