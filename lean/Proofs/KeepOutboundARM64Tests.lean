import Proofs.KeepOutboundARM64Control

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 28000

variable {c : Context} {s t u : State} {m n : Memory} {a b : Address}
open VarintLength.ARM64 (write64_outside write8_perm write8_allPerm read64_after_write64 read64_write64_disjoint)
open MplexHeader.ARM64.Memory (Agree)
variable {ps : List Peer} {q : Cursor} {i j k : Nat}

theorem test15 (h : Body c s q t) (pc : t.pc = atSite c.base 15) :
    ∃ u, Steps c [plain c 15,plain c 16] t u ∧ Body c s q u ∧
      u.pc = atSite c.base (if prefixSize c.input ≤ q.i then 27 else 17) := by
  obtain ⟨u,run,pc',live,mem,sp,regs⟩ := boundBranch 0 h.data.frame.image h.running pc
  change u.pc = atSite c.base (if (t.readReg64 (.gpr 20)).toNat ≤
    (t.readReg64 (.gpr 23)).toNat then 27 else 17) at pc'
  rw [h.kept,h.forward] at pc'
  exact ⟨u,run.steps,h.same live mem sp regs,pc'⟩

theorem test29 (h : Body c s q t) (pc : t.pc = atSite c.base 29) :
    ∃ u, Steps c [plain c 29,plain c 30] t u ∧ Body c s q u ∧
      u.pc = atSite c.base (if c.input.quota ≤ q.total then 58 else 31) := by
  obtain ⟨u,run,pc',live,mem,sp,regs⟩ := boundBranch 1 h.data.frame.image h.running pc
  change u.pc = atSite c.base (if (t.readReg64 (.gpr 25)).toNat ≤
    (t.readReg64 (.gpr 22)).toNat then 58 else 31) at pc'
  rw [h.quota,h.total] at pc'
  exact ⟨u,run.steps,h.same live mem sp regs,pc'⟩

theorem test31 (h : Body c s q t) (pc : t.pc = atSite c.base 31) :
    ∃ u, Steps c [plain c 31,plain c 32] t u ∧ Body c s q u ∧
      u.pc = atSite c.base (if c.input.peers.length ≤ q.i then 58 else 33) := by
  obtain ⟨u,run,pc',live,mem,sp,regs⟩ := boundBranch 2 h.data.frame.image h.running pc
  change u.pc = atSite c.base (if (t.readReg64 (.gpr 21)).toNat ≤
    (t.readReg64 (.gpr 23)).toNat then 58 else 33) at pc'
  rw [h.size,h.forward] at pc'
  exact ⟨u,run.steps,h.same live mem sp regs,pc'⟩

theorem testReverse (h : Body c s ⟨.reverse,ps,i,j,k⟩ t) (pc : t.pc = atSite c.base 41) :
    ∃ u, Steps c [plain c 41] t u ∧ Body c s ⟨.reverse,ps,i,j,k⟩ u ∧
      u.pc = atSite c.base (if j = 0 then 58 else 42) := by
  obtain ⟨u,run,body,pc'⟩ := guardAt h ⟨41,by decide⟩ pc
    (r:=.gpr 24) (nz:=false) (off:=68) (target:=58) rfl rfl
  have rev : (t.readReg64 (.gpr 24)).toNat = j := h.reverse (by intro e;cases e)
  have eq : t.readReg64 (.gpr 24#5) = 0#64 ↔ j = 0 := by rw [← rev]; bv_omega
  exact ⟨u,run,body,by simpa [eq] using pc'⟩

theorem test40 (h : Body c s q t) (pc : t.pc = atSite c.base 40) {bit : Bool}
    (val : t.readReg64 .x0 = ListOutbound.outcome bit) :
    ∃ u, Steps c [plain c 40] t u ∧ Body c s q u ∧ u.pc = atSite c.base (if bit then 41 else 56) := by
  obtain ⟨u,run,body,pc'⟩ := guardAt h ⟨40,by decide⟩ pc
    (r:=.x0) (nz:=false) (off:=64) (target:=56) rfl rfl
  rw [val] at pc'
  exact ⟨u,run,body,by cases bit <;> exact pc'⟩

theorem test50 (h : Body c s q t) (pc : t.pc = atSite c.base 50) {bit : Bool}
    (val : t.readReg64 .x0 = ListOutbound.outcome bit) :
    ∃ u, Steps c [plain c 50] t u ∧ Body c s q u ∧ u.pc = atSite c.base (if bit then 41 else 51) := by
  obtain ⟨u,run,body,pc'⟩ := guardAt h ⟨50,by decide⟩ pc
    (r:=.x0) (nz:=true) (off:=18446744073709551580#64) (target:=41) (by decide +kernel) (by decide +kernel)
  rw [val] at pc'
  exact ⟨u,run,body,by cases bit <;> exact pc'⟩

end Libp2p.KeepOutbound.ARM64
