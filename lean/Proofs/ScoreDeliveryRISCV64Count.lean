import Proofs.ScoreDeliveryRISCV64Min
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



variable {m : Machine} {a cap mask old x : Word} {f : Controls}

def ChildTrace (c : Call) (p : Mapping) (a old : Word) (xs : Trace) :=
  xs.length ≤ 617 ∧ ∃ v w, Operands c p v a old ∧ BehaviourPenalty.RISCV64.Run (c.child a) p v xs w

def TraceOf (c : Call) (p : Mapping) (a old : Word) (on : Prop) [Decidable on] (xs : Trace) :=
  if on then ChildTrace c p a old xs else xs = []

theorem counted (e : Boundary c p s) (aok : c.counter a)
    (h : StateAt c p s t 38 m f mask)
    (reg : t.regs.get? .x10 = some a) (limit : t.regs.get? .x13 = some cap)
    (input : loadWord p m a = old) :
    ∃ xs u, count c p a old cap t xs u ∧ ChildTrace c p a old xs ∧
      StateAt c p s u 68 (storeWord p m a (capped .riscv64 old cap)) (stepFlags f old cap) mask := by
  obtain ⟨v,call,ops,st,rom,sp,mem,fc,slots,addr,bound⟩ := child e aok h reg limit input
  obtain ⟨xs,w,run,len,after,ptr,cap0,val⟩ := counter e aok ops st rom sp mem fc slots addr bound
  obtain ⟨y,g,mid,arg,cap1,sum,inf,mag⟩ := reloadCounter e aok after ptr cap0 val
  obtain ⟨u,last,done⟩ := clamp e aok mid arg cap1 sum inf mag
  exact ⟨xs,u,⟨v,w,call,run,g.append last⟩,⟨len,v,w,ops,run⟩,done⟩

def firstResult (c : Call) (p : Mapping) (s : Machine) := firstStep .riscv64 (storeWord p) c.state c.q s
def firstFlags (c : Call) (s : Machine) :=
  if c.q.first = 0 then controls s else stepFlags (controls s) c.q.firstCount c.q.firstCap

theorem first (e : Boundary c p s)
    (h : StateAt c p s t (if c.q.first = 0#64 then 68 else 36) s (controls s) (maskOf c))
    (reg : t.regs.get? .x10 = some (cell c.state c.q)) (topic : t.regs.get? .x16 = some (topicSlot c.state c.q)) :
    ∃ xs u, firstRun c p t xs u ∧ TraceOf c p c.firstPtr c.q.firstCount (c.q.first ≠ 0) xs ∧
      StateAt c p s u 68 (firstResult c p s) (firstFlags c s) (maskOf c) := by
  unfold firstRun firstResult firstStep firstFlags TraceOf
  by_cases z : c.q.first = 0
  · have eq : c.q.first = 0#64 := z
    rw [if_pos eq] at h
    exact ⟨[],t,by rw [if_pos z];exact ⟨rfl,rfl⟩,by rw [if_neg (show ¬c.q.first ≠ 0 from fun h => h z)],by simp only [if_pos z];exact h⟩
  have nz : c.q.first ≠ 0#64 := z
  rw [if_neg nz] at h
  obtain ⟨l36,sp,mem,ctl,slots⟩ := h
  let m36 := t
  have src36 : m36.regs.get? .x10 = some (cell c.state c.q) := by
    exact reg
  let m37 := advanceRegister c.base 36 m36 .x10 (c.firstPtr)
  have ex36 := Observed.RISCV64.execute_addi (prepared c.base 36 m36)
    _ (.Regidx 10) (.Regidx 10) (24) (cell c.state c.q)
    (reg10 _ _ ((prepare_read (by decide)).trans src36)) (put10 _ _)
  obtain ⟨h36,l37⟩ := l36.writeReg (j:=37) e .x10 (c.firstPtr) rfl (by decide) rfl ex36
  have r36 : Recorded c (event c.base 36) m36 m37 := h36.recorded rfl
  have ptr37 : m37.regs.get? .x16 = some (topicSlot c.state c.q) := by
    simp (disch := decide) only [m37,m36,go_other,advance_other,advance_known,store_other,proceeded,redirected,topic]
  have ok37 : c.readable (topicSlot c.state c.q+368) 8 := ⟨rfl,(.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))))⟩
  have value37 : loadWord p m37 (topicSlot c.state c.q+368) = c.q.firstCap := by
    exact slots.2.2.2.2.2.1
  let m38 := advanceRegister c.base 37 m37 .x13 (c.q.firstCap)
  obtain ⟨h37,l38⟩ := l37.load (j:=38) (word:=c.q.firstCap) (ptr:=topicSlot c.state c.q) (a:=topicSlot c.state c.q+368) e
    (.Regidx 16) (.Regidx 13) 368 .x13 id rfl ok37 (alignRead e ok37) rfl
    (reg16 _ _ ((prepare_read (by decide)).trans ptr37)) value37 put13 rfl (by decide) rfl
  have r37 : Recorded c (event c.base 37 (some (topicSlot c.state c.q+368,8))) m37 m38 := by
    apply h37.recorded
    change event c.base 37 ((m37.regs.get? .x16).map (fun x => (x + 368#64,8))) = _
    rw [ptr37]; rfl

  have next : StateAt c p s m38 38 s (controls s) (maskOf c) := by
    refine ⟨l38,?_,mem.same rfl,?_,slots.same rfl⟩
    all_goals simp (disch := decide) only [controls,m38,m37,m36,advance_other,sp] <;> exact ctl
  have arg : m38.regs.get? .x10 = some c.firstPtr := by
    simp (disch := decide) only [m38,m37,advance_other,advance_known]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,old,_⟩ := e.inputs
  obtain ⟨xs,u,done,child,w⟩ := counted e (.inl rfl) next arg (advance_known _ _ _ _ _ (by decide)) old
  refine ⟨xs,u,?_,?_,?_⟩
  · rw [if_neg z]; exact ⟨_,r36 (r37 (.done _)),done⟩
  · rw [if_pos z]; exact child
  · simp only [if_neg z]; exact w

theorem meshCount (e : Boundary c p s) : loadWord p (firstResult c p s) c.meshPtr = c.q.meshCount := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cnt,_⟩ := e.inputs
  unfold firstResult firstStep
  split
  · exact cnt
  have diff : c.firstPtr ≠ c.meshPtr := by unfold Call.firstPtr Call.meshPtr; bv_omega
  exact (away e (.inr (.inl rfl)) (canRead (.inr (.inr rfl))) diff _).trans cnt

end Libp2p.ScoreDelivery.RISCV64
