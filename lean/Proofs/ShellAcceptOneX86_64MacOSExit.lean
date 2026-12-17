import Proofs.ShellAcceptOneX86_64MacOSCapture
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open PeerEvict.X86_64 (Stable readStored)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
variable {r : Rights} {τ : Word} {b : Word} {s t u v : Cpu} {m n : Mem} {fd : Word} {err : Code} {snapshot : Mem}

def exitPath : List (Fin 27) := [24, 25, 26]

theorem close (e : Boundary r τ b s) (h : Resumed snapshot τ s v (exitPC b)) :
    ∃ t, Single r b v (exitTrace b s) t ∧ Preserved s t ∧ t.regs.rax = 0 ∧ t.mem = v.mem := by
  have im := loaded e h.saved.1
  have ra := h.saved.1.read (p:=s.regs.rsp) (fun _ hp ho => (e.separate _ ho).2.1 hp)
  have validRet := e.canonicalRet
  have stack := h.stack
  have pc := h.pc
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩ := h.keep
  simp [frame,exitPC,ret,BitVec.sub_eq_add_neg] at validRet stack pc
  apply execute e (xs:=exitPath)
  simp [exitPath,exitTrace,Preserved,Located, trace, roll, effect, Kept, permits, observationAt, instructions, sites, offsets,
      Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Value.uval,
      Value.isZero, Cpu.undefBit, Value.writeView, BitVec.add_assoc,
      (show Value.trunc .d 514#64 = 514#64 by decide),
      (show Value.trunc .d 0#64 = 0#64 by decide),(show Value.trunc .d 8#64 = 8#64 by decide),
      frame,exitPC,ret,word,BitVec.sub_eq_add_neg,
    pc,stack,im,h.live,ra,validRet,e.retR,a0,a1,a2,a3,a4,a5,a6,a7,a8]

end Libp2p.ShellAcceptOne.X86_64.MacOS
