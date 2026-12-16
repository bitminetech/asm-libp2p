import Proofs.ScoreDeliveryRISCV64Start
import Proofs.ScoreDeliveryRISCV64Transfer
import Proofs.ScoreInvalidRISCV64Equal
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {m : Machine} {a cap mask old : Word} {f : Controls}

def Operands (c : Call) (p : Mapping) (v : Machine) (a old : Word) :=
  BehaviourPenalty.RISCV64.Entry (c.child a) p v ∧
  loadWord p v a = old ∧ loadWord p v (c.frame+48) = 1

theorem child (e : Boundary c p s) (aok : c.counter a)
    (h : StateAt c p s t 38 m f mask)
    (reg : t.regs.get? .x10 = some a) (limit : t.regs.get? .x13 = some cap)
    (input : loadWord p m a = old) :
    ∃ v, Segment c.base c.caller t (invoke c) v ∧ Operands c p v a old ∧
      Stable p s v ∧ ImageMapped (p.view v) c.base ∧ v.regs.get? .x2 = some c.frame ∧ Frame c p m v ∧ controls v = f ∧
      Slots c p v mask ∧ loadWord p v (c.frame+32) = a ∧ loadWord p v (c.frame+40) = cap := by
  obtain ⟨l38,sp,mem,ctl,slots⟩ := h
  let m38 := t
  have ptr38 : m38.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m38,go_other,advance_other,advance_known,store_other,proceeded,redirected,reg,limit,sp]
  have val38 : m38.regs.get? .x10 = some (a) := by
    simp (disch := decide) only [m38,go_other,advance_other,advance_known,store_other,proceeded,redirected,reg,limit,sp]
  have ok38 : c.writable (c.frame+32) := (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))
  let m39 := storeAdvanced p c.base 38 m38 (c.frame+32) (a)
  obtain ⟨h38,l39⟩ := l38.store (j:=39) (word:=a) (ptr:=c.frame) (a:=c.frame+32) e
    (.Regidx 10) (.Regidx 2) 32 rfl ok38 (alignWrite e ok38) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr38)) (reg10 _ _ ((prepare_read (by decide)).trans val38)) rfl
  have r38 : Recorded c (event c.base 38 (some (c.frame+32,8))) m38 m39 := by
    apply h38.recorded
    change event c.base 38 ((m38.regs.get? .x2).map (fun x => (x + 32#64,8))) = _
    rw [ptr38]; rfl
  have ptr39 : m39.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m39,m38,go_other,advance_other,advance_known,store_other,proceeded,redirected,reg,limit,sp]
  have val39 : m39.regs.get? .x13 = some (cap) := by
    simp (disch := decide) only [m39,m38,go_other,advance_other,advance_known,store_other,proceeded,redirected,reg,limit,sp]
  have ok39 : c.writable (c.frame+40) := (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
  let m40 := storeAdvanced p c.base 39 m39 (c.frame+40) (cap)
  obtain ⟨h39,l40⟩ := l39.store (j:=40) (word:=cap) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 13) (.Regidx 2) 40 rfl ok39 (alignWrite e ok39) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr39)) (reg13 _ _ ((prepare_read (by decide)).trans val39)) rfl
  have r39 : Recorded c (event c.base 39 (some (c.frame+40,8))) m39 m40 := by
    apply h39.recorded
    change event c.base 39 ((m39.regs.get? .x2).map (fun x => (x + 40#64,8))) = _
    rw [ptr39]; rfl
  have src40 : m40.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m40,m39,m38,go_other,advance_other,advance_known,store_other,proceeded,redirected,reg,limit,sp]
  let m41 := advanceRegister c.base 40 m40 .x11 (c.frame+48)
  have ex40 := Observed.RISCV64.execute_addi (prepared c.base 40 m40)
    _ (.Regidx 2) (.Regidx 11) (48) (c.frame)
    (read_x2 _ _ ((prepare_read (by decide)).trans src40)) (put11 _ _)
  obtain ⟨h40,l41⟩ := l40.writeReg (j:=41) e .x11 (c.frame+48) rfl (by decide) rfl ex40
  have r40 : Recorded c (event c.base 40) m40 m41 := h40.recorded rfl
  obtain ⟨edge,st⟩ := transferCounter e l41
  let v := enterCounter c.base m41
  have r41 : Recorded c (event c.base 41) m41 v := edge.recorded rfl
  have pc : v.regs.get? .PC = some (c.base-368) := read_put _ _ _
  have link : v.regs.get? .x1 = some (c.base+168) := by
    rw [show v = enterCounter c.base m41 by rfl,enterCounter,read_put_other _ _ _ _ (by decide),read_put,linkCounter]
  have stack : v.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [v,enterCounter_other,m41,m40,m39,m38,go_other,advance_other,advance_known,store_other,proceeded,redirected,reg,limit,sp]
  have ent : BehaviourPenalty.RISCV64.Entry (c.child a) p v := by
    apply e.add a aok v st pc link stack
    all_goals simp (disch := decide) only [v,enterCounter_other,m41,m40,m39,m38,go_other,advance_other,advance_known,store_other,proceeded,redirected,reg,limit,sp]
  have eq : v.mem = (storeWord p (storeWord p t (c.frame+32) a) (c.frame+40) cap).mem := rfl
  have frame : Frame c p m v := (Frame.word e (Frame.word e mem (.inr (.inr (.inr (.inr (.inl rfl))))) a) (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) cap).same eq
  have kept : Slots c p v mask := (Slots.store e (Slots.store e slots (.inl rfl) a) (.inr (.inl rfl)) cap).same eq
  refine ⟨v,r38 (r39 (r40 (r41 (.done _)))),⟨ent,(Frame.read e frame aok).trans input,kept.2.2.2.2.1⟩,
    st,l41.loaded,stack,frame,?_,kept,?_,?_⟩
  · simp (disch := decide) only [controls,v,enterCounter_other,m41,m40,m39,m38,go_other,advance_other,advance_known,store_other,proceeded,redirected,reg,limit,sp]
    exact ctl
  · rw [sameRead p eq,away e ok39 (canRead ok38) (by bv_omega)]
    exact latest e _ ok38 _
  · rw [sameRead p eq]; exact latest e _ ok39 _

theorem counter (e : Boundary c p s) (aok : c.counter a) (operands : Operands c p t a old)
    (st : Stable p s t) (validText : ImageMapped (p.view t) c.base) (sp : t.regs.get? .x2 = some c.frame)
    (mem : Frame c p m t) (fc : controls t = f) (slots : Slots c p t mask)
    (addr : loadWord p t (c.frame+32) = a) (bound : loadWord p t (c.frame+40) = cap) :
    ∃ xs u, BehaviourPenalty.RISCV64.Run (c.child a) p t xs u ∧ xs.length ≤ 617 ∧
      StateAt c p s u 42 (storeWord p m a (increase .riscv64 old).1)
        (raised f (BehaviourPenalty.RISCV64.raisedFlags (increase .riscv64 old).2)) mask ∧
      loadWord p u (c.frame+32) = a ∧ loadWord p u (c.frame+40) = cap ∧
      loadWord p u a = (increase .riscv64 old).1 := by
  obtain ⟨entry,x,y⟩ := operands
  have right : BehaviourPenalty.RISCV64.ReferenceClaim := BehaviourPenalty.RISCV64.equal.reference
  have timing : BehaviourPenalty.RISCV64.TerminationClaim := BehaviourPenalty.RISCV64.equal.termination
  have abi : BehaviourPenalty.RISCV64.ABIClaim := BehaviourPenalty.RISCV64.equal.abi
  have effects : BehaviourPenalty.RISCV64.EffectsClaim := BehaviourPenalty.RISCV64.equal.effects
  obtain ⟨xs,u,run,res,_⟩ := right _ _ _ entry
  obtain ⟨_,_,timed,len,_⟩ := timing _ _ _ entry
  obtain ⟨rfl,rfl⟩ := ScoreInvalid.RISCV64.Counter.closed_unique run.retires timed.retires
  obtain ⟨_,_,call,_,_,regs⟩ := abi _ _ _ entry
  obtain ⟨rfl,rfl⟩ := ScoreInvalid.RISCV64.Counter.closed_unique run.retires call.retires
  obtain ⟨_,_,done,tags,io,cycles,choice⟩ := effects _ _ _ entry
  obtain ⟨rfl,rfl⟩ := ScoreInvalid.RISCV64.Counter.closed_unique run.retires done.retires

  obtain ⟨g,ram⟩ := BehaviourPenalty.RISCV64.counterFrame entry run
  have ref : BehaviourPenalty.RISCV64.reference (c.child a) p t = increase .riscv64 old := by
    change BehaviourPenalty.update .riscv64 (loadWord p t a) (loadWord p t (c.frame+48)) = _
    rw [x,y]; rfl
  rw [ref] at res
  obtain ⟨ctl,status,initF,initM,endF,endM⟩ := res.floating
  have stable : Stable p s u := by
    refine ⟨?_,tags.trans st.tags,io.trans st.effects,cycles.trans st.cycles,choice.trans st.choices,
      st.ordinary.trans ram,?_,fun _ => g⟩
    · intro r keep notF notM
      refine (regs r ?_).trans (st.registers _ keep notF notM)
      cases r <;> first | rfl | contradiction
    · rw [endF,endM]
      have prev := st.control
      rw [initF,initM] at prev
      exact .flags prev _
  have wordEq : u.mem = (storeWord p t a (increase .riscv64 old).1).mem := res.memory
  have rom : ImageMapped (p.view u) c.base := by
    have same := patchAway (t:=t) e (.inr aok) (increase .riscv64 old).1 c.text (fun _ => Or.inl)
    intro j hj
    have len : image.length ≤ executableExtent := by decide +kernel
    have here := region_contains_offset _ e.textValid j (Nat.lt_of_lt_of_le hj len)
    have imageT : ImageMapped (p.view t) c.base := by
      exact validText
    change (u.mem[(p.physical _).toNat]?).getD 0 = _
    rw [wordEq]
    exact (same _ here).trans (imageT j hj)
  refine ⟨xs,u,run,len,⟨⟨stable,rom,res.returned⟩,(regs .x2 rfl).trans sp,
    (Frame.set mem a _).same wordEq,?_,(Slots.store e slots (.inr (.inr aok)) _).same wordEq⟩,?_,?_,?_⟩
  · rw [← fc,controls,controls,initF,initM,endF,endM]; rfl
  · rw [sameRead p wordEq,away e (.inr aok) (canRead (.inl (.inr (.inr (.inr (.inr (.inl rfl))))))) (apart e aok (.inr (.inr (.inr (.inr (.inl rfl))))))]; exact addr
  · rw [sameRead p wordEq,away e (.inr aok) (canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) (apart e aok (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))]; exact bound
  · rw [sameRead p wordEq]; exact latest e _ (.inr aok) _

end Libp2p.ScoreDelivery.RISCV64
