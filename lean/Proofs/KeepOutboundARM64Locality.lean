import Proofs.KeepOutboundARM64Scalar
import Proofs.KeepOutboundARM64Patch

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append ambient write8_allPerm)
variable {base : Address} {s t u : State} {tr tr' : List Access} {inst : Instr}
set_option maxHeartbeats 4500000

theorem permissions (s : State) (a : Address) (b : BitVec 8) (ok : scalar inst = true)
    (safe : PeerSafe (observe s inst) a) (grant : granted s inst) :
    granted (patchState s a b) inst := by
  unfold scalar at ok
  split at ok <;> try contradiction
  all_goals try trivial
  all_goals simp only [granted,ListOutbound.ARM64.granted,address_patch,MemWidth.bytes,pairBytes] at grant ⊢
  all_goals try simp only [patchState,State.setMem,Memory.canWrite,write8_allPerm] <;> exact grant
  · rename_i r1 r2 mode
    let p := (evalAddrMode s mode).1
    have away : ¬ Span p 16 a := safe.2 ⟨p,16,false⟩ rfl
    have l : ¬ Span p 8 a := by rintro ⟨i,hi,eq⟩; exact away ⟨i,by omega,eq⟩
    have r : ¬ Span (p+8) 8 a := by
      rintro ⟨i,hi,eq⟩; exact away ⟨8+i,by omega,by rw [eq,BitVec.ofNat_add,BitVec.add_assoc];rfl⟩
    exact ⟨(read_permission s p a b l).trans grant.1,(read_permission s (p+8) a b r).trans grant.2⟩
  · rename_i r mode
    exact (data_agree s _ a 8 b (safe.2 ⟨_,8,false⟩ rfl)).canRead.trans grant
  · rename_i r mode
    exact (data_agree s _ a 4 b (safe.2 ⟨_,4,false⟩ rfl)).canRead.trans grant

theorem commute (base : Address) (s : State) (a : Address) (b : BitVec 8) (ok : scalar inst = true)
    (safe : PeerSafe (observe s inst) a) :
    (program base).evalInst inst (patchState s a b) = patchState ((program base).evalInst inst s) a b := by
  unfold scalar at ok
  split at ok <;> try contradiction
  · exact stp_patch _ _ _ _ _ _ _ safe
  · exact ldp_patch _ _ _ _ _ _ _ safe
  · exact ldr_patch _ _ _ _ _ _ safe
  · exact str_patch _ _ _ _ _ _ safe
  · exact ldr32_patch _ _ _ _ _ _ safe
  · exact str32_patch _ _ _ _ _ _ safe
  all_goals try rfl
  · rename_i nz r off
    cases r <;> simp only [Program.evalInst,execInstWithSvc,State.readReg,register_patch]
    all_goals split <;> split <;> rfl
  · rename_i off
    change (if s.pstate.c then (patchState s a b).setPC (s.pc+off) else (patchState s a b).advancePC) =
      patchState (if s.pstate.c then s.setPC (s.pc+off) else s.advancePC) a b
    split <;> rfl
  · rename_i op rd rn rm amount
    cases op <;> rfl
  · rename_i op rd rn imm
    cases op <;> rfl

end Libp2p.KeepOutbound.ARM64
