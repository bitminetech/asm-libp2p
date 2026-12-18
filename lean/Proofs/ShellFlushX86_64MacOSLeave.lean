import Proofs.ShellFlushX86_64MacOSSave
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {b : Word} {s t u v : Cpu} {m n : Mem}


variable {τ : Word} {q : ShellConnEvent.Request} {l : ShellDrop.Lease}


theorem leave (e : Boundary r τ b s q l) (h : StateAt b s 278 m v)
    (safe : Stable (owned τ s q) s.mem m) (backing : saved s m) :
    ∃ u, Single r b v (leaveTrace b s) u ∧ Preserved s u ∧ u.regs.rax = v.regs.rax ∧ u.mem = m := by
  obtain ⟨ip,live,stk,held,mem⟩ := h
  have im := loaded e safe
  obtain ⟨k6,k7,k8⟩ := held
  obtain ⟨s144,s136,s128,s120,s112,s104⟩ := backing
  have rd144 := (e.scratch 144 (by decide)).1
  have rd136 := (e.scratch 136 (by decide)).1
  have rd128 := (e.scratch 128 (by decide)).1
  have rd120 := (e.scratch 120 (by decide)).1
  have rd112 := (e.scratch 112 (by decide)).1
  have rd104 := (e.scratch 104 (by decide)).1
  have back := retStable e safe
  have can := e.canonicalRet
  unfold ret at can back
  simp [word,frame,link,desc,BitVec.add_assoc,BitVec.sub_eq_add_neg,context,events,store] at s144 s136 s128 s120 s112 s104 rd144 rd136 rd128 rd120 rd112 rd104 stk
  apply execute (xs:=leavePath) e
  simp -implicitDefEqProofs [trace,Located,roll,effect,Kept,permits,
    observationAt,instructions,sites,offsets,Cpu.setReg,Regs.set,
    Regs.get,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,Value.uval,Value.isZero,
    Cpu.undefBit,Value.writeView,Cc.eval,Flags.fromResult,Flags.logic,Flags.sub,
    Flags.subResult,Value.trunc,Size.mask,BitVec.and_allOnes,fullMask,word,
    BitVec.add_assoc,store,Held,leavePath,leaveTrace,ip,
    live,stk,mem,im,Preserved,frame,
    BitVec.sub_eq_add_neg,Kept,ret,back,can,e.retR,
    k6,k7,k8,s144,s136,s128,
    s120,s112,s104,rd144,rd136,rd128,
    rd120,rd112,rd104]

end Libp2p.ShellFlush.X86_64.MacOS
