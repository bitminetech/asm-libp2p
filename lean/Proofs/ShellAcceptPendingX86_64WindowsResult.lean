import Proofs.ShellAcceptPendingX86_64WindowsCalls
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {q : Request}


variable {dest slot fd : Word}

theorem sign (x : Word) : Value.msb .q x = decide (2^63 ≤ x.toNat) := by
  change x.msb = _
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.msb_eq_true_iff_two_mul_ge,decide_eq_true_eq]
  omega
theorem resultStep
    (e : Boundary r b s q) (safe : Stable (owned s q) s.mem m)
    (h : StateAt b s 143 m v) (c : cursor s q v)
    (ptr : v.regs.r14 = dest) (atSlot : v.regs.r13 = slot) (value : m.readSize .q (frame s+184) = fd) :
    ∃ u, Single r b v (resultTrace b s) u ∧
      StateAt b s (if 2^63 ≤ fd.toNat then 275 else 156) m u ∧ cursor s q u ∧ u.regs.r14 = dest ∧ u.regs.r13 = slot ∧ u.regs.rax = fd := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨ct,ev,nv⟩ := c
  obtain ⟨k6,k7,k8⟩ := held
  have rd := ((e.scratch 184 (by decide)).1)
  simp [word,BitVec.ofNat_eq_ofNat] at rd value
  have ok58 : canonical (b+275#64) = true := e.targets 275 (by decide)
  apply execute (xs:=resultPath) e
  simp only [StateAt,cursor]
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,readSite,writeSite,instructions,sites,offsets,
    Cpu.setReg,Regs.set,Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
    Value.uval,Value.isZero,Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,
    Flags.logic,Flags.sub,Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,
    fullMask,word,BitVec.add_assoc,store,Held,resultPath,
    resultTrace,ip,live,stk,mem,im,
    k6,k7,k8,ptr,atSlot,value,
    ct,ev,nv,ok58,sign,rd]
  all_goals by_cases cond : 2^63 ≤ fd.toNat <;> simp [cond,word,BitVec.add_assoc,Cpu.setRipChecked,Cpu.setRip,ip,live,stk,mem,im,k6,k7,k8,ptr,atSlot,value,ct,ev,nv,ok58,sign,rd]

end Libp2p.ShellAcceptPending.X86_64.Windows
