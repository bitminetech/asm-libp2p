import Proofs.KeepOutboundARM64Control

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

theorem forwardOne (h : Body c s q t) (e : Entry c s) (bound : q.i < c.input.peers.length)
    (site : Fin words.length) (pc : t.pc = atSite c.base site.val)
    (decode : instructions[site.val]! = .addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 1 false) :
    ∃ u, Steps c [plain c site.val] t u ∧ Body c s {q with i := q.i+1} u ∧ u.pc = atSite c.base (site.val+1) := by
  have run := inc h site pc decode
  refine ⟨_,run,⟨⟨h.data,h.running,h.sp,h.platform⟩,
    h.array,h.kept,h.size,h.total,?_,h.reverse,h.quota,h.node⟩,?_⟩
  · change (t.readReg64 (.gpr 23) + 1).toNat = q.i + 1
    rw [BitVec.toNat_add,h.forward,Nat.mod_eq_of_lt (by have := bounded e; simp;omega)]
    rfl
  · change t.pc + 4 = _
    rw [pc]; exact nextPC _ _

theorem skipToHead (h : Body c s ⟨.forward,ps,i,j,k⟩ t)
    (e : Entry c s) (bound : i < c.input.peers.length) (pc : t.pc = atSite c.base 56) :
    ∃ u, Steps c [plain c 56,plain c 57] t u ∧ Inv c s ⟨.forward,ps,i+1,j,k⟩ u := by
  obtain ⟨v,run,hv,pv⟩ := forwardOne h e bound ⟨56,by decide⟩ pc rfl
  obtain ⟨u,run',hu,pu⟩ := jump hv ⟨57,by decide⟩ pv (off:=18446744073709551504#64) (target:=29) (by decide +kernel) (by decide +kernel)
  exact ⟨u,run.join run',hu,pu⟩

theorem enterSearch (h : Body c s ⟨.count,ps,i,0,k⟩ t) (pc : t.pc = atSite c.base 27) :
    ∃ u, Steps c [plain c 27,plain c 28] t u ∧ Inv c s ⟨.forward,ps,prefixSize c.input,prefixSize c.input,k⟩ u := by
  have a := stepAt h.data.frame.image h.running ⟨27,by decide⟩ pc
    (inst:=move (.gpr 23) (.gpr 20)) rfl trivial
  rw [move_effect] at a
  let v := (t.writeReg64 (.gpr 23) (t.readReg64 (.gpr 20))).advancePC
  have pv : v.pc = atSite c.base 28 := by change t.pc + 4 = _;rw [pc];exact nextPC c.base 27
  have b := stepAt (s:=v) h.data.frame.image h.running ⟨28,by decide⟩ pv
    (inst:=move (.gpr 24) (.gpr 20)) rfl trivial
  rw [move_effect] at b
  refine ⟨_,a.steps.join b.steps,⟨⟨h.data,h.running,h.sp,h.platform⟩,h.array,h.kept,h.size,h.total,
    h.kept,fun _ => h.kept,h.quota,h.node⟩,?_⟩
  change v.pc + 4 = _
  rw [pv];exact nextPC c.base 28

private theorem subOne (a : Address) : (AddWithCarry64 a 18446744073709551614#64 true).1 = a - 1#64 := by
  change (1#65 + (18446744073709551614#65 + a.setWidth 65)).setWidth 64 = _
  rw [← BitVec.add_assoc, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65),BitVec.sub_eq_add_neg,BitVec.add_comm]

theorem backwardOne (h : Body c s ⟨.reverse,ps,i,j+1,k⟩ t) (pc : t.pc = atSite c.base 42) :
    ∃ u, Steps c [plain c 42] t u ∧ Body c s ⟨.reverse,ps,i,j,k⟩ u ∧ u.pc = atSite c.base 43 := by
  let op := Instr.addSubImm .W64 .SUB (.gpr 24) (.gpr 24) 1 false
  have step := stepAt h.data.frame.image h.running ⟨42,by decide⟩ pc (inst:=op) rfl trivial
  have effect : (program c.base).evalInst op t =
      (t.writeReg64 (.gpr 24) (t.readReg64 (.gpr 24)-1)).advancePC := by
    simp [op,Program.evalInst,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg,subOne]
  rw [effect] at step
  refine ⟨_,step.steps,⟨⟨h.data,h.running,h.sp,h.platform⟩,h.array,h.kept,h.size,h.total,
    h.forward,?_,h.quota,h.node⟩,?_⟩
  · intro _
    have eq : (t.readReg64 (.gpr 24)).toNat = j+1 := h.reverse (by intro e;cases e)
    change (t.readReg64 (.gpr 24)-1).toNat = j
    bv_omega
  · change t.pc + 4 = _
    rw [pc];exact nextPC c.base 42

end Libp2p.KeepOutbound.ARM64
