import Proofs.KeepOutboundARM64Tests
import Proofs.KeepOutboundARM64Lookup
import Proofs.KeepOutboundARM64Advance

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

theorem counted (e : Entry c s) (h : Body c s ⟨.count,c.input.peers,i,0,k⟩ t)
    (pc : t.pc = atSite c.base 15) (inside : i < prefixSize c.input) (le : k ≤ i)
    {bit : Bool} (known : Classified c.input.outbound c.input.peers i bit) :
    ∃ u, Steps c ([plain c 15,plain c 16] ++ invokeTrace c 0 c.input.peers i ++ [plain c 24,plain c 25,plain c 26]) t u ∧ Inv c s ⟨.count,c.input.peers,i+1,0,k+bit.toNat⟩ u := by
  obtain ⟨a,ra,ha,pa⟩ := test15 h pc
  change a.pc = atSite c.base (if prefixSize c.input ≤ i then 27 else 17) at pa
  rw [if_neg (Nat.not_le_of_gt inside)] at pa
  obtain ⟨b,rb,hb,pb,val⟩ := invoke e ha 0 pa ha.forward known
  have rc := countAdd hb pb
  let v := (b.writeReg64 (.gpr 22) (b.readReg64 (.gpr 22) + b.readReg64 .x0)).advancePC
  have hi : i < c.input.peers.length := Nat.lt_of_lt_of_le inside (Nat.min_le_right _ _)
  have hv : Body c s ⟨.count,c.input.peers,i,0,k+bit.toNat⟩ v := by
    refine ⟨⟨hb.data,hb.running,hb.sp,hb.platform⟩,hb.array,hb.kept,hb.size,?_,
      hb.forward,hb.reverse,hb.quota,hb.node⟩
    change (b.readReg64 (.gpr 22) + b.readReg64 .x0).toNat = k+bit.toNat
    have cnt : (b.readReg64 (.gpr 22)).toNat = k := hb.total
    rw [val,BitVec.toNat_add,cnt]
    have := bounded e
    cases bit <;> simp [ListOutbound.outcome] <;> omega
  have pv : v.pc = atSite c.base 25 := by change b.pc + 4 = _;rw [pb];exact nextPC c.base 24
  obtain ⟨d,rd,hd,pd⟩ := forwardOne hv e hi ⟨25,by decide⟩ pv rfl
  obtain ⟨u,ru,hu,pu⟩ := jump hd ⟨26,by decide⟩ pd (off:=18446744073709551572#64)
    (target:=15) (by decide +kernel) (by decide +kernel)
  exact ⟨u,(((ra.join rb).join rc).join rd).join ru,hu,pu⟩

theorem scanRight (e : Entry c s) (h : Body c s ⟨.forward,ps,i,j,k⟩ t)
    (pc : t.pc = atSite c.base 29) (need : k < c.input.quota) (inside : i < c.input.peers.length)
    {bit : Bool} (known : Classified c.input.outbound ps i bit) :
    ∃ u, Steps c ([plain c 29,plain c 30,plain c 31,plain c 32] ++ invokeTrace c 1 ps i ++ [plain c 40]) t u ∧ Body c s ⟨.forward,ps,i,j,k⟩ u ∧
      u.pc = atSite c.base (if bit then 41 else 56) := by
  obtain ⟨a,ra,ha,pa⟩ := test29 h pc
  change a.pc = atSite c.base (if c.input.quota ≤ k then 58 else 31) at pa
  rw [if_neg (Nat.not_le_of_gt need)] at pa
  obtain ⟨b,rb,hb,pb⟩ := test31 ha pa
  change b.pc = atSite c.base (if c.input.peers.length ≤ i then 58 else 33) at pb
  rw [if_neg (Nat.not_le_of_gt inside)] at pb
  obtain ⟨d,rd,hd,pd,val⟩ := invoke e hb 1 pb hb.forward known
  obtain ⟨u,ru,hu,pu⟩ := test40 hd pd val
  exact ⟨u,((ra.join rb).join rd).join ru,hu,pu⟩

theorem scanLeft (e : Entry c s) (h : Body c s ⟨.reverse,ps,i,j+1,k⟩ t)
    (pc : t.pc = atSite c.base 41) {bit : Bool} (known : Classified c.input.outbound ps j bit) :
    ∃ u, Steps c ([plain c 41,plain c 42] ++ invokeTrace c 2 ps j ++ [plain c 50]) t u ∧ Body c s ⟨.reverse,ps,i,j,k⟩ u ∧
      u.pc = atSite c.base (if bit then 41 else 51) := by
  obtain ⟨a,ra,ha,pa⟩ := testReverse h pc
  rw [if_neg (Nat.succ_ne_zero j)] at pa
  obtain ⟨b,rb,hb,pb⟩ := backwardOne ha pa
  obtain ⟨d,rd,hd,pd,val⟩ := invoke e hb 2 pb (hb.reverse (by intro bad;cases bad)) known
  obtain ⟨u,ru,hu,pu⟩ := test50 hd pd val
  exact ⟨u,((ra.join rb).join rd).join ru,hu,pu⟩

end Libp2p.KeepOutbound.ARM64
