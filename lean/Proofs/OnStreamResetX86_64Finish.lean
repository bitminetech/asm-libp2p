import Proofs.OnStreamResetX86_64Memory
import Proofs.OnStreamResetX86_64Call
import Proofs.StreamResetX86_64Equal
namespace Libp2p.OnStreamReset.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem finish (e : Boundary r b s q) (live : t.ms = none) (kept : Kept s t)
    (pc : t.rip = b+87) (sp : t.regs.rsp = frame s) (st : Stable (owned s q) s.mem t.mem) :
    ∃ f, Segment r b t (resume b s) f ∧ Preserved s f ∧ f.regs.rax = 0#64 ∧
      f.mem = t.mem ∧ Footprint s f q := by
  have im := loaded e st
  have readRet := st.read (p := s.regs.rsp) (fun _ j z => (e.separate _ z).2.2.2.2.1 j)
  have can := e.canonicalRet
  simp only [ret] at can
  have up : frame s + 8#64 = s.regs.rsp := BitVec.sub_add_cancel _ _
  let xs : List (Fin 24) := [21,22,23]
  have proof : Located b t xs ∧ trace t xs = resume b s ∧ Preserved s (roll t xs) ∧
      (roll t xs).regs.rax = 0#64 ∧ (roll t xs).mem = t.mem := by
    simp [xs,resume,Preserved,roll,trace,Located,offsets,effect,OnStreamClose.X86_64.zero,
      observationAt,instructions,sites,Cpu.setReg,Regs.set,Cpu.setFlags,Cpu.setRip,Cpu.setRipChecked,
      Value.writeView,BitVec.add_assoc,up,sp,pc,live,im,readRet,ret,can,
      (show Value.trunc .d 0#64 = 0#64 by decide),Cpu.undefBit,Regs.get]
    exact kept
  have run := proof.1.run e.code (by rw [proof.2.1]; simp [resume,permits,e.readReturn])
  obtain ⟨pres,x,m⟩ := proof.2.2
  exact ⟨_,proof.2.1 ▸ run,pres,x,m,by unfold Footprint; rw [m]; exact st⟩

theorem segment_unique {r : Rights} {b : Val} {s t u : Cpu} {xs ys : List Observation}
    (h : Segment r b s xs t) (g : Segment r b s ys u) (len : xs.length = ys.length) : t = u := by
  induction h generalizing u ys with
  | stop => cases g <;> simp_all
  | next i pc live fetch grant exec rest ih =>
    cases g with
    | stop => simp at len
    | next j _ _ fetch' _ _ rest' =>
      have same := Option.some.inj (fetch.symm.trans fetch')
      rw [← same] at rest'
      exact ih rest' (Nat.succ.inj len)


end Libp2p.OnStreamReset.X86_64
