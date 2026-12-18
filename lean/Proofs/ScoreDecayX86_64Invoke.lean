import Proofs.DecayX86_64Equal
import Proofs.ScoreDecayX86_64Invariant
namespace Libp2p.ScoreDecay.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {v w : Store} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}
open StreamQueue.X86_64 (weaken self)


theorem invoke (e : Boundary r b s q v) {k : Edge} (ok : k.ok q) {j : Job} (jobs : k.work q = [j])
    (slot : Slot q j) (back : resume b k = location b (k.dst q))
    (d : Frame s q t w) (h : Prepared b s q k j t) :
    ∃ u, Child b s k j w t u ∧ Frame s q u (applyOne decay w j) ∧ Ready b s q u (k.dst q) := by
  have en := e.loader k ok j (by rw [jobs]; simp) t (readyCall d h)
  obtain ⟨pc,sp,linkRet,arg0,arg1,arg2,cur⟩ := h
  have c0 : Decay.X86_64.counter t = w j.counter := by
    unfold Decay.X86_64.counter
    rw [arg0]
    exact d.data.field (.counter slot)
  have c1 : Decay.X86_64.factor t = w j.factor := by
    unfold Decay.X86_64.factor
    rw [arg1]
    exact d.data.field (.factor slot)
  have c2 : Decay.X86_64.threshold t = w 976 := by
    unfold Decay.X86_64.threshold
    change read t.mem (t.regs.rdx) = _
    rw [arg2]
    exact d.data.field .threshold
  have hval : Decay.X86_64.output t = decay (w j.counter) (w j.factor) (w 976) := by
    unfold Decay.X86_64.output
    rw [c0,c1,c2]
    rfl
  obtain ⟨u,run,_,det,_⟩ := Decay.X86_64.equal.termination _ _ en
  obtain ⟨y,r1,_,mem,_⟩ := Decay.X86_64.equal.reference _ _ en
  have same := det _ r1; subst y
  obtain ⟨x,r2,retPc,retSp,live,gpr,vectors⟩ := Decay.X86_64.equal.abi _ _ en
  have same := det _ r2; subst x
  obtain ⟨z,r3,env,fp⟩ := Decay.X86_64.equal.effects _ _ en
  have same := det _ r3; subst z
  unfold Decay.X86_64.referenceMemory at mem
  rw [arg0,hval] at mem
  obtain ⟨st,data⟩ := stateWrite e d.stable d.data slot
  unfold write at st data
  rw [← mem] at st data
  refine ⟨_,⟨en,arg0,arg1,arg2,sp,linkRet,c0,c1,c2,run⟩,?_,?_⟩

  · refine ⟨st,data,live,?_,control d.fp fp,?_⟩
    · exact ⟨(gpr .r12 (by simp)).trans d.kept.1,(gpr .r13 (by simp)).trans d.kept.2.1,
        (gpr .r14 (by simp)).trans d.kept.2.2.1,(gpr .r15 (by simp)).trans d.kept.2.2.2⟩
    · exact fun i hi => (vectors i hi).trans (d.vectors i hi)
  · refine ⟨retPc.trans (linkRet.trans back),?_,?_⟩
    · rw [retSp,sp,link,BitVec.sub_add_cancel]
    have g8 : u.regs.r8 = t.regs.r8 := gpr .r8 (by simp)
    have g9 : u.regs.r9 = t.regs.r9 := gpr .r9 (by simp)
    have g10 : u.regs.r10 = t.regs.r10 := gpr .r10 (by simp)
    have g11 : u.regs.r11 = t.regs.r11 := gpr .r11 (by simp)
    have gb : u.regs.rbx = t.regs.rbx := gpr .rbx (by simp)
    have gp : u.regs.rbp = t.regs.rbp := gpr .rbp (by simp)
    generalize k.dst q = spot at cur ⊢
    cases spot <;> first | exact True.intro | simpa only [registers,cursor,g8,g9,g10,g11,gb,gp] using cur

end Libp2p.ScoreDecay.X86_64
