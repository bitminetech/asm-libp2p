import Proofs.KeepOutboundARM64Indexed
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

theorem swapCells (e : Entry c s) (h : Body c s ⟨.reverse,ps,i,j,k⟩ t)
    (pc : t.pc = atSite c.base 51) (hi : i < c.input.peers.length) (hj : j < c.input.peers.length) :
    ∃ u, Steps c [element c 51 i false,element c 52 j false,element c 53 j true,element c 54 i true] t u ∧ Body c s ⟨.reverse,exchange ps (j,i),i,j,k⟩ u ∧ u.pc = atSite c.base 55 := by
  have perm : ps.Perm c.input.peers := h.data.perm
  have len := perm.length_eq
  let x := ps[i]'(by omega)
  let y := ps[j]'(by omega)
  have xi : ps[i]? = some x := List.getElem?_eq_getElem (by omega)
  have yj : ps[j]? = some y := List.getElem?_eq_getElem (by omega)
  have back : (t.readReg64 (.gpr 24)).toNat = j := h.reverse (by intro bad;cases bad)
  have ra := loadPeer e h ⟨51,by decide⟩ pc (.gpr 23) (.gpr 9) h.forward xi rfl
  let v := (t.writeReg64 (.gpr 9) (x.setWidth 64)).advancePC
  have pv : v.pc = atSite c.base 52 := by change t.pc + 4 = _;rw [pc];exact nextPC c.base 51
  have hv : Body c s ⟨.reverse,ps,i,j,k⟩ v :=
    h.update h.data h.running rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have rb := loadPeer e hv ⟨52,by decide⟩ pv (.gpr 24) (.gpr 10) back yj rfl
  let w := (v.writeReg64 (.gpr 10) (y.setWidth 64)).advancePC
  have pw : w.pc = atSite c.base 53 := by change v.pc + 4 = _;rw [pv];exact nextPC c.base 52
  have rc := storePeer (t:=w) e h.data.frame h.running h.array ⟨53,by decide⟩ pw
    (.gpr 24) (.gpr 9) back hj (v:=x) rfl rfl
  let z := (w.setMem (w.mem.write32 (c.cell j) x)).advancePC
  have pz : z.pc = atSite c.base 54 := by change w.pc + 4 = _;rw [pw];exact nextPC c.base 53
  have fr : Frame c s z.mem := h.data.frame.listWrite e hj x
  have rd := storePeer (t:=z) e fr h.running h.array ⟨54,by decide⟩ pz
    (.gpr 23) (.gpr 10) h.forward hi (v:=y) rfl rfl
  let u := (z.setMem (z.mem.write32 (c.cell i) y)).advancePC
  have store : Contents c u.mem (exchange ps (j,i)) := by
    simp only [exchange,yj,xi]
    exact (h.data.contents.set e hj x len).set e hi y (by simp [len])
  have data : Data c s (exchange ps (j,i)) u.mem :=
    ⟨fr.listWrite e hi y,(h.data.saved.cell e hj x).cell e hi y,store,
      (exchange_perm _ _).trans perm⟩
  refine ⟨u,((ra.join rb).join rc).join rd,⟨⟨data,h.running,h.sp,h.platform⟩,
    h.array,h.kept,h.size,h.total,h.forward,fun _ => back,h.quota,h.node⟩,?_⟩
  change z.pc + 4 = _
  rw [pz];exact nextPC c.base 54

theorem afterSwap (e : Entry c s) (h : Body c s ⟨.reverse,ps,i,j,k⟩ t)
    (pc : t.pc = atSite c.base 55) (hi : i < c.input.peers.length) (room : k < prefixSize c.input) :
    ∃ u, Steps c [plain c 55,plain c 56,plain c 57] t u ∧ Inv c s ⟨.forward,ps,i+1,j,k+1⟩ u := by
  have run := inc h ⟨55,by decide⟩ pc (r:=.gpr 22) rfl
  let v := (t.writeReg64 (.gpr 22) (t.readReg64 (.gpr 22)+1)).advancePC
  have pv : v.pc = atSite c.base 56 := by change t.pc + 4 = _;rw [pc];exact nextPC c.base 55
  have hv : Body c s ⟨.forward,ps,i,j,k+1⟩ v := by
    refine ⟨⟨h.data,h.running,h.sp,h.platform⟩,h.array,h.kept,h.size,?_,h.forward,
      fun _ => h.reverse (by intro bad;cases bad),h.quota,h.node⟩
    change (t.readReg64 (.gpr 22) + 1).toNat = k + 1
    have total : (t.readReg64 (.gpr 22)).toNat = k := h.total
    have := bounded e
    have : k < c.input.peers.length := Nat.lt_of_lt_of_le room (Nat.min_le_right _ _)
    rw [BitVec.toNat_add,total,Nat.mod_eq_of_lt (by simp;omega)]
    rfl
  obtain ⟨u,run',goal⟩ := skipToHead hv e hi pv
  exact ⟨u,run.join run',goal⟩

end Libp2p.KeepOutbound.ARM64
